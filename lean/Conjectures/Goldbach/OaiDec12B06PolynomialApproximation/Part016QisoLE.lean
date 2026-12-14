import Mathlib.Tactic.Abel
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.Tower
section

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

lemma Hom.congr_f {X : Cx} {Y : Cx} {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} (h : f = g) {i : ℤ} (x : X.E i) :
    f.f i x = g.f i x := by rw [h]
lemma Hom.congr_H {X : Cx} {Y : Cx} {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} (h : f = g) {i : ℤ} (x : X.H i) :
    f.H i x = g.H i x := by rw [h]

/-- A complex of complexes, in nonnegative horizontal degrees. -/
structure Tower (X : ℕ → Cx.{u}) where
  d (p : ℕ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X p) (X (p+1)))
  d_d (p : ℕ) : (d (p+1)).comp (d p) = 0

@[simp] alias projbpi189p0 := Tower.d_d

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

@[simp] lemma d_d_f (T : Tower X) (p : ℕ) (x : (X p).E i) :
    (T.d (p+1)).f i ((T.d p).f i x) = 0 := Hom.congr_f (T.d_d p) x

@[simp] lemma d_d_H (T : Tower X) (p : ℕ) (x : (X p).H i) :
    (T.d (p+1)).H i ((T.d p).H i x) = 0 := by simpa [-projbpi189p0] using Hom.congr_H (T.d_d p) x

structure Hom (T : Tower X) (U : Tower Y) where
  app (p : ℕ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X p) (Y p))
  comm (p : ℕ) : (U.d p).comp (app p) = (app (p+1)).comp (T.d p)

class IsLinear (T : Tower X) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] : Prop where
  linear (p : ℕ) : (T.d p).Linear R

@[simp] lemma linear_d (T : Tower X) [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) : (T.d p).Linear R :=
  IsLinear.linear p

@[simp] lemma d_f_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).E i) :
    (T.d p).f i (r • x) = r • (T.d p).f i x := linear_d ..

@[simp] lemma d_H_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).H i) :
    (T.d p).H i (r • x) = r • (T.d p).H i x := (linear_d T p).H_smul ..

local instance fieldbpi189p1 : OAI.piProjectionType (@Cx.scalarInt) := @Cx.scalarInt in
lemma linear_int (T : Tower X) : T.IsLinear ℤ where
  linear _ := Cx.Hom.linear_int _

namespace Hom

@[simp] lemma comm_f (f : T.Hom U) (p : ℕ) (x : (X p).E i) :
    (U.d p).f i ((f.app p).f i x) = (f.app (p+1)).f i ((T.d p).f i x) :=
  Cx.Hom.congr_f (f.comm p) x

@[simp] lemma comm_H (f : T.Hom U) (p : ℕ) (x : (X p).H i) :
    (U.d p).H i ((f.app p).H i x) = (f.app (p+1)).H i ((T.d p).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm p) x

lemma app_injective : Function.Injective (app : Hom T U → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {α β : Hom T U} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (T : Tower X) : Hom T T where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom U V) (α : Hom T U) : Hom T V where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id T).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom U V) (α : Hom T U) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom T U) : (id U).comp α = α := rfl
@[simp] lemma comp_id (α : Hom T U) : α.comp (id T) = α := rfl
lemma comp_assoc {A : ℕ → Cx} {W : Tower A} (γ : Hom V W) (β : Hom U V) (α : Hom T U) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

instance : Zero (Hom T U) := ⟨⟨0, by simp⟩⟩
instance : Add (Hom T U) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : Neg (Hom T U) :=
  ⟨fun α => ⟨-α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : Sub (Hom T U) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : SMul ℕ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩
instance : SMul ℤ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp⟩⟩

instance : AddCommGroup (Hom T U) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (p : ℕ) : (0 : Hom T U).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom T U) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom T U) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom T U) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl

def Linear (f : T.Hom U) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] : Prop :=
  ∀ p, (f.app p).Linear R

def Semilinear (f : T.Hom U) (σ : R →+* S) [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar S] : Prop :=
  ∀ p, (f.app p).Semilinear σ

end Hom

/-! ## Total -/

/-- Vertical degree. Kept as `vdeg` to shield the dependent occurrences
from definitional simplification (cast through addition). -/
abbrev vdeg (i : ℤ) (p : ℕ) : ℤ := i - p

/-- Solve vertical degree equations. Open `OAI.NumberTheory.Transcendence.Cx.Tower` to use. -/

abbrev Entries (_ : Tower X) (i : ℤ) := ∀ p : ℕ, (X p).E (vdeg i p)

def horAux (T : Tower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  AddMonoidHom.pi fun
    | 0 => 0
    | p+1 => ((X (p+1)).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp <|
        ((T.d p).f _).comp (Pi.evalAddMonoidHom _ p)

def verAux (T : Tower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  AddMonoidHom.pi fun p => sign p • (((X p).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp (Pi.evalAddMonoidHom _ p))

@[simp] lemma horAux_zero (h : i+1=j) (x : T.Entries i) : T.horAux h x 0 = 0 := rfl
@[simp] lemma horAux_succ (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.horAux h x (p+1) = (X (p+1)).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((T.d p).f _ (x p)) := rfl
@[simp] lemma verAux_apply (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.verAux h x p = sign p • (X p).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (x p) := rfl

/-- Product total, differential `d_h + sign p • d_v`. -/
def tot (T : Tower X) : Cx where
  E i := .of (T.Entries i)
  d h := T.horAux h + T.verAux h
  d_d {i j k} h g x := by
    change (T.horAux g + T.verAux g) ((T.horAux h + T.verAux h) x) = 0
    funext p
    match p with
    | 0 => simp
    | 1 => simp [-OAI.NumberTheory.Transcendence.projb136p1, ← Cx.Hom.comm]
    | p+1+1 => simp [-OAI.NumberTheory.Transcendence.projb136p1, ← Cx.Hom.comm]

def eval (p : ℕ) : T.tot.E i →+ (X p).E (vdeg i p) := Pi.evalAddMonoidHom _ p
def pack (T : Tower X) (x : T.Entries i) : T.tot.E i := x

@[simp] lemma eval_pack (x : T.Entries i) (p : ℕ) : eval p (T.pack x) = x p := rfl
@[simp] lemma pack_eval (x : T.tot.E i) : T.pack (fun p => eval p x) = x := rfl

lemma tot_ext {x y : T.tot.E i} (h : ∀ p, eval p x = eval p y) : x = y :=
  funext h

@[simp] lemma eval_reindex (p : ℕ) (h : i=j) (x : T.tot.E i) :
    eval p (T.tot.reindex h x) = (X p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval p x) := by subst j; rfl

/-- Horizontal part. -/
def hor (T : Tower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.horAux h
/-- Vertical part (signed). -/
def ver (T : Tower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.verAux h

@[simp] lemma eval_zero_hor (h : i+1=j) (x : T.tot.E i) : eval 0 (T.hor h x) = 0 := rfl
@[simp] lemma eval_succ_hor (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval (p+1) (T.hor h x) =
      (X (p+1)).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((T.d p).f _ (eval p x)) := rfl
@[simp] lemma eval_ver (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval p (T.ver h x) = sign p • (X p).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval p x) := rfl

lemma tot_d (T : Tower X) (h : i+1=j) :
    T.tot.d h = T.hor h + T.ver h := rfl

@[simp] lemma eval_zero_d (h : i+1=j) (x : T.tot.E i) :
    eval 0 (T.tot.d h x) = (X 0).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval 0 x) := by simp [tot_d]

@[simp] lemma eval_succ_d (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval (p+1) (T.tot.d h x) =
      (X (p+1)).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((T.d p).f _ (eval p x)) -
        sign p • (X (p+1)).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval (p+1) x) := by
  simp [tot_d, sub_eq_add_neg]

/-- Include one entry. -/
def entry (T : Tower X) (p : ℕ) (h : j = vdeg i p) : (X p).E j →+ T.tot.E i :=
  (AddMonoidHom.single _ p).comp ((X p).reindex h)

@[simp] lemma eval_entry (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    eval p (T.entry p h x) = (X p).reindex h x := Pi.single_eq_same ..

@[simp] lemma eval_entry_ne (hne : q ≠ p) (h : j = vdeg i p) (x : (X p).E j) :
    eval q (T.entry p h x) = 0 := Pi.single_eq_of_ne hne _

lemma d_entry (g : i+1=k) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    T.tot.d g (T.entry p h x) =
      T.entry (p+1) (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((T.d p).f _ x) +
        sign p • T.entry p rfl ((X p).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) x) := by
  apply tot_ext; intro q
  simp only [tot_d, AddMonoidHom.add_apply, map_add, eval_ver, map_zsmul]
  congr 1
  · cases q with
    | zero => simp
    | succ q => obtain rfl|hne := eq_or_ne q p <;> simp [*]
  · obtain rfl|hne := eq_or_ne q p <;> simp [*]

lemma surjective_eval (T : Tower X) (p : ℕ) (i : ℤ) :
    Function.Surjective (eval (T := T) (i := i) p) :=
  fun x => ⟨T.entry p rfl x, by simp⟩

lemma subsingleton_tot (h : ∀ p, Subsingleton ((X p).E (vdeg i p))) :
    Subsingleton (T.tot.E i) :=
  ⟨fun _ _ => tot_ext (fun _ => Subsingleton.elim _ _)⟩

lemma isGE_tot {b : ℤ} (h : ∀ p, (X p).IsGE b) : T.tot.IsGE b :=
  fun _ _ => subsingleton_tot (fun p => h p _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)))

section
variable [∀ p, (X p).Scalar R] [T.IsLinear R]

instance scalarTot : T.tot.Scalar R where
  inst i := (inferInstance : Module R (T.Entries i))
  d_smul {i j} h r x := by
    let : ∀ n, Module R (T.tot.E n) := fun n => (inferInstance : Module R (T.Entries n))
    have step (n : ℤ) (p : ℕ) (y : T.tot.E n) : eval p (r • y) = r • eval p y := rfl
    apply tot_ext; intro p
    cases p
    · rw [eval_zero_d, step, step, eval_zero_d, d_smul]
    · rw [eval_succ_d, step, step, step, eval_succ_d, d_f_smul, reindex_smul,
        d_smul, smul_comm (sign _), smul_sub]

@[simp] lemma eval_smul (p : ℕ) (r : R) (x : T.tot.E i) :
    eval p (r • x) = r • eval p x := rfl

@[simp] lemma entry_smul (p : ℕ) (h : j = vdeg i p) (r : R) (x : (X p).E j) :
    T.entry p h (r • x) = r • T.entry p h x := by
  apply tot_ext; intro q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

end

instance smulCommTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S]
    [∀ p, SMulCommClass R S ((X p).E (vdeg i p))] :
    SMulCommClass R S (T.tot.E i) := (inferInstance : SMulCommClass R S (T.Entries i))

instance isScalarTowerTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S] [SMul R S]
    [∀ p, IsScalarTower R S ((X p).E (vdeg i p))] :
    IsScalarTower R S (T.tot.E i) := (inferInstance : IsScalarTower R S (T.Entries i))

/-! ## Mapping -/

def packAdd (T : Tower X) {A : Type*} [AddCommGroup A] (f : ∀ p, A →+ (X p).E (vdeg i p)) :
    A →+ T.tot.E i := AddMonoidHom.pi f

@[simp] lemma eval_packAdd {A : Type*} [AddCommGroup A] (p : ℕ)
    (f : ∀ p, A →+ (X p).E (vdeg i p)) (a : A) :
    eval p (T.packAdd f a) = f p a := rfl

namespace Hom

def tot (f : T.Hom U) : (OAI.NumberTheory.Transcendence.Cx.Hom (T.tot) (U.tot)) where
  f _ := U.packAdd fun p => ((f.app p).f _).comp (eval p)
  comm _ _ := by apply tot_ext; intro p; cases p <;> simp

@[simp] lemma eval_tot (p : ℕ) (f : T.Hom U) (x : T.tot.E i) :
    eval p (f.tot.f _ x) = (f.app p).f _ (eval p x) := rfl

lemma tot_entry (f : T.Hom U) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    f.tot.f _ (T.entry p h x) = U.entry p h ((f.app p).f _ x) := by
  apply tot_ext; intro q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

@[simp] lemma tot_id : (id T).tot = Cx.Hom.id _ := rfl
@[simp] lemma tot_comp (g : U.Hom V) (f : T.Hom U) :
    (g.comp f).tot = g.tot.comp f.tot := rfl
@[simp] lemma tot_zero : (0 : T.Hom U).tot = 0 := rfl
@[simp] lemma tot_add (f g : T.Hom U) : (f+g).tot = f.tot + g.tot := rfl
@[simp] lemma tot_sub (f g : T.Hom U) : (f-g).tot = f.tot - g.tot := rfl
@[simp] lemma tot_neg (f : T.Hom U) : (-f).tot = -f.tot := rfl

lemma Semilinear.tot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Y p).Scalar S] [U.IsLinear S]
    {σ : R →+* S} {f : T.Hom U} (h : f.Semilinear σ) : f.tot.Semilinear σ :=
  fun _ _ _ => tot_ext fun _ => h ..

lemma Linear.tot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Y p).Scalar R] [U.IsLinear R]
    {f : T.Hom U} (h : f.Linear R) : f.tot.Linear R :=
  fun _ _ _ => tot_ext fun _ => h ..

lemma injective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Injective ((f.app p).f (vdeg i p))) :
    Function.Injective (f.tot.f i) := fun _ _ e =>
  tot_ext fun p => h p (congrArg (eval p) e)

lemma surjective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Surjective ((f.app p).f (vdeg i p))) :
    Function.Surjective (f.tot.f i) := by
  intro y
  choose x hx using fun p => h p (eval p y)
  exact ⟨T.pack x, tot_ext hx⟩

lemma bijective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Bijective ((f.app p).f (vdeg i p))) :
    Function.Bijective (f.tot.f i) :=
  ⟨f.injective_tot i (fun p => (h p).1), f.surjective_tot i (fun p => (h p).2)⟩

lemma exact_tot (f : T.Hom U) (g : U.Hom V) (i : ℤ)
    (h : ∀ p, Function.Exact ((f.app p).f (vdeg i p)) ((g.app p).f (vdeg i p))) :
    Function.Exact (f.tot.f i) (g.tot.f i) := by
  intro y
  constructor
  · intro e
    have a p := (h p (eval p y)).mp (congrArg (eval p) e)
    choose x hx using a
    exact ⟨T.pack x, tot_ext hx⟩
  · rintro ⟨x,rfl⟩
    apply tot_ext; intro p
    exact (h p _).mpr ⟨_,rfl⟩

lemma shortExact_tot (f : T.Hom U) (g : U.Hom V)
    (h : ∀ p, ShortExact (f.app p) (g.app p)) :
    ShortExact f.tot g.tot where
  inj _ := f.injective_tot _ (fun p => (h p).inj _)
  exact _ := exact_tot f g _ (fun p => (h p).exact _)
  surj _ := g.surjective_tot _ (fun p => (h p).surj _)

end Hom

/-! ## Edge -/

def π (T : Tower X) : (OAI.NumberTheory.Transcendence.Cx.Hom (T.tot) (X 0)) where
  f _ := ((X 0).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp (eval 0)
  comm _ _ := by simp

@[simp] lemma π_f_apply (x : T.tot.E i) :
    T.π.f i x = (X 0).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval 0 x) := rfl

@[simp] lemma π_tot (f : T.Hom U) : U.π.comp f.tot = (f.app 0).comp T.π := by apply Cx.Hom.ext; intro i x; simp

@[simp] lemma linear_π [∀ p, (X p).Scalar R] [T.IsLinear R] : T.π.Linear R := by intro i r x; simp

def πHomotopy (T : Tower X) : Homotopy ((T.d 0).comp T.π) 0 where
  s _ := ((X 1).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp (eval 1)
  s_d _ _ := by simp

@[simp] lemma d_π_H (x : T.tot.H i) : (T.d 0).H i (T.π.H i x) = 0 := by
  simpa using DFunLike.congr_fun (T.πHomotopy.H_eq i) x

variable {Z : Cx} {Z' : Cx}

def aug (T : Tower X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X 0))) (w : (T.d 0).comp a = 0) : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (T.tot)) where
  f _ := (T.entry 0 (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp (a.f _)
  comm h z := by
    have e : (T.d 0).f _ (a.f _ z) = 0 := Cx.Hom.congr_f w z
    simp [d_entry, e, -OAI.NumberTheory.Transcendence.projb136p1, ← Cx.Hom.comm]
    apply tot_ext; intro p
    obtain rfl|hne := eq_or_ne p 0 <;> simp [*, -OAI.NumberTheory.Transcendence.projb136p1]

section
variable (a : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X 0))) (w : (T.d 0).comp a = 0)

@[simp] lemma aug_f_apply (z : Z.E i) :
    (T.aug a w).f i z = T.entry 0 (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (a.f i z) := rfl

@[simp] lemma π_aug : T.π.comp (T.aug a w) = a := by apply Cx.Hom.ext; intro i x; simp

lemma map_aug (b : (OAI.NumberTheory.Transcendence.Cx.Hom (Z') (Y 0))) (w' : (U.d 0).comp b = 0)
    (f : T.Hom U) (g : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (Z'))) (h : b.comp g = (f.app 0).comp a) :
    (U.aug b w').comp g = f.tot.comp (T.aug a w) := by
  apply Cx.Hom.ext
  intro i z
  have e : b.f _ (g.f _ z) = (f.app 0).f _ (a.f _ z) := Cx.Hom.congr_f h z
  simp [f.tot_entry, e]

lemma semilinear_aug [Z.Scalar R] [∀ p, (X p).Scalar S] [T.IsLinear S] {σ : R →+* S}
    (h : a.Semilinear σ) : (T.aug a w).Semilinear σ := by
  intro i r z
  simp [h.map_smul]

lemma linear_aug [Z.Scalar R] [∀ p, (X p).Scalar R] [T.IsLinear R] (h : a.Linear R) :
    (T.aug a w).Linear R := semilinear_aug a w h.semi

end

/-! ## Fiber -/

namespace Hom

abbrev fiber (f : T.Hom U) : Tower (fun p => Cx.fiber (f.app p)) where
  d p := Cx.fiber.map _ _ (f.comm p).symm
  d_d _ := by apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext <;> simp

@[simp] lemma fiber_d (f : T.Hom U) (p : ℕ) :
    f.fiber.d p = Cx.fiber.map _ _ (f.comm p).symm := rfl

def fiberAdd {A : Cx} {B : Cx} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))} {G : Type*} [AddCommGroup G]
    (a : G →+ A.E i) (b : G →+ B.E (i-1)) : G →+ (Cx.fiber f).E i := a.prod b

@[simp] lemma fiberAdd_apply {A : Cx} {B : Cx} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))} {G : Type*} [AddCommGroup G]
    (a : G →+ A.E i) (b : G →+ B.E (i-1)) (x : G) :
    fiberAdd (f := f) a b x = Cx.fiber.mk (a x) (b x) := rfl

/-- Fiber commutes with totalization. -/
def totFiber (f : T.Hom U) : Cx.fiber f.tot ≅ f.fiber.tot where
  hom := {
    f _ := f.fiber.packAdd fun p => fiberAdd
      ((eval p).comp Cx.fiber.fst)
      (sign p • (((Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp ((eval p).comp Cx.fiber.snd)))
    comm _ _ := by
      apply tot_ext; intro p; apply Cx.fiber.ext <;> cases p <;> simp [smul_sub]
      abel }
  inv := {
    f _ := fiberAdd
      (T.packAdd fun p => Cx.fiber.fst.comp (eval p))
      (U.packAdd fun p => sign p • (((Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp (Cx.fiber.snd.comp (eval p))))
    comm _ _ := by
      apply Cx.fiber.ext <;> apply tot_ext <;> intro p <;> cases p <;> simp [smul_sub]
      abel }
  hom_inv_id := by apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext <;> apply tot_ext <;> intro p <;> simp
  inv_hom_id := by apply Cx.Hom.ext; intro i x; apply tot_ext; intro p; apply Cx.fiber.ext <;> simp

variable (f : T.Hom U)

@[simp] lemma eval_totFiber_hom (p : ℕ) (x : (Cx.fiber f.tot).E i) :
    eval p (f.totFiber.hom.f _ x) =
      Cx.fiber.mk (eval p (Cx.fiber.fst x))
        (sign p • (Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval p (Cx.fiber.snd x))) := rfl

@[simp] lemma eval_fst_totFiber_inv (p : ℕ) (x : f.fiber.tot.E i) :
    eval p (Cx.fiber.fst (f.totFiber.inv.f _ x)) = Cx.fiber.fst (eval p x) := rfl

@[simp] lemma eval_snd_totFiber_inv (p : ℕ) (x : f.fiber.tot.E i) :
    eval p (Cx.fiber.snd (f.totFiber.inv.f _ x)) =
      sign p • (Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (Cx.fiber.snd (eval p x)) := rfl

variable [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] [T.IsLinear R] [U.IsLinear R]
  [hf : ∀ p, Fact ((f.app p).Linear R)]

instance : f.fiber.IsLinear R where
  linear p := Cx.fiber.linear_map _ _ (f.comm p).symm (linear_d T p) (linear_d U p)

lemma linear_totFiber_hom [Fact (f.tot.Linear R)] : f.totFiber.hom.Linear R := by
  intro i r x
  apply tot_ext; intro p; apply Cx.fiber.ext <;> simp [smul_comm (sign _)]

lemma linear_totFiber_inv [Fact (f.tot.Linear R)] : f.totFiber.inv.Linear R :=
  linear_iso_inv _ (linear_totFiber_hom _)

end Hom
end Tower
end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.TowerExact
section

/-!
# Exactness and quasi-isomorphisms for product totalizations

* `Tower.exact_of_columns`, `Hom.qiso_tot` -- no boundedness hypotheses.
* `Tower.edge_low` -- if column cohomology vanishes below n, total
  cohomology in degree n maps isomorphically to the kernel of
  `HColumn 0 → HColumn 1`.
* More generally `edge_injective`, `edge_exact` under diagonal
  exactness on column cohomology.
* `qiso_aug_of_column_cohomology` -- exact augmented rows on column cohomology.
* `qiso_aug` -- exact augmented rows, columns uniformly bounded below.

For the first results we use completeness for the decreasing filtration
by columns. For the last we instead clear from high columns to low.
-/

section
noncomputable section

universe u v

namespace OAI.NumberTheory.Transcendence.Cx.Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}}
  {T : Tower X} {U : Tower Y}
  {i j k : ℤ} {p q : ℕ}

/-! ## Clearing low columns -/

/-- Supported in columns `p` and above. -/
def InFil (p : ℕ) (x : T.tot.E i) : Prop := ∀ q, q < p → eval q x = 0

variable {x y : T.tot.E i}

lemma InFil.mono (h : InFil p x) (hle : q ≤ p) : InFil q x :=
  fun _ hq => h _ (hq.trans_le hle)

lemma inFil_succ : InFil (p+1) x ↔ InFil p x ∧ eval p x = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h p (by omega)⟩, ?_⟩
  rintro ⟨h,e⟩ q hq
  obtain rfl|hne := eq_or_ne q p
  · exact e
  · exact h _ (by omega)

@[simp] lemma inFil_bot : InFil 0 x := fun _ _ => by omega
@[simp] lemma inFil_zero : InFil p (0 : T.tot.E i) := fun _ _ => map_zero _

lemma InFil.add (hx : InFil p x) (hy : InFil p y) : InFil p (x+y) :=
  fun q hq => by rw [map_add, hx q hq, hy q hq, add_zero]

lemma InFil.sub (hx : InFil p x) (hy : InFil p y) : InFil p (x-y) :=
  fun q hq => by rw [map_sub, hx q hq, hy q hq, sub_zero]

lemma inFil_entry (T : Tower X) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    InFil p (T.entry p h x) :=
  fun _ hq => eval_entry_ne hq.ne h x

lemma InFil.leading_d (hx : InFil p x) (h : i+1=j) :
    eval p (T.tot.d h x) = sign p • (X p).d (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (eval p x) := by
  cases p with
  | zero => simp
  | succ p => simp [hx p]

lemma InFil.d (hx : InFil p x) (h : i+1=j) : InFil p (T.tot.d h x) := by
  intro q hq
  rw [(hx.mono hq.le).leading_d, hx q hq, map_zero, smul_zero]

lemma InFil.cycle (hx : InFil p x) (hc : T.tot.Cycle x) :
    (X p).Cycle (eval p x) := by
  have e := hx.leading_d rfl
  rw [hc.d_zero, map_zero, eq_comm, sign_smul_eq_zero] at e
  exact (cycle_iff (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega) : vdeg i p+1 = vdeg (i+1) p) _).mpr e

lemma bdry_d_eval (hc : T.tot.Cycle x) (p : ℕ) :
    (X (p+1)).Bdry ((T.d p).f _ (eval p x)) := by
  have e := congrArg (eval (p+1)) (hc.d_zero rfl)
  rw [eval_succ_d, map_zero, sub_eq_zero] at e
  rw [← bdry_reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega) : vdeg i p = vdeg (i+1) (p+1)), e]
  exact (bdry_d ..).zsmul _

lemma InFil.leading_class (hx : InFil p x) (hc : T.tot.Cycle x) :
    (T.d p).H _ ((X p).cl (eval p x)) = 0 := by
  have hy := hx.cycle hc
  rw [Cx.Hom.H_cl _ hy, cl_eq_zero (hy.map _)]
  exact bdry_d_eval hc p

lemma d_entry_cycle (T : Tower X) (g : i+1=k)
    (h : j = vdeg i p) {a : (X p).E j} (ha : (X p).Cycle a) :
    T.tot.d g (T.entry p h a) = T.entry (p+1) (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((T.d p).f _ a) := by
  simp [d_entry, ha.d_zero]

lemma InFil.clear (hx : InFil p x) (hb : (X p).Bdry (eval p x)) (g : j+1=i) :
    ∃ z, InFil p z ∧ InFil (p+1) (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := hb.exists_d_eq (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega) : vdeg j p + 1 = _)
  have hz := inFil_entry T p (i := j) rfl (sign p • a)
  refine ⟨_, hz, inFil_succ.mpr ⟨hx.sub (hz.d g), ?_⟩⟩
  rw [map_sub, hz.leading_d]
  simp [ha]

/-- Clearing the leading column, using exactness after vertical cohomology.
Costs one column of precision in the primitive. -/
lemma InFil.clear_succ (hx : InFil (p+1) x) (hc : T.tot.Cycle x)
    (he : Function.Exact ((T.d p).H (vdeg i (p+1))) ((T.d (p+1)).H _)) (g : j+1=i) :
    ∃ z, InFil p z ∧ InFil (p+2) (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := (he _).mp (hx.leading_class hc)
  obtain ⟨b,hb,rfl⟩ := cl_surj a
  rw [Cx.Hom.H_cl _ hb, eq_comm, cl_eq_cl (hx.cycle hc) (hb.map _)] at ha
  let w := T.entry p (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega) : vdeg i (p+1) = vdeg j p) b
  have dw : T.tot.d g w = T.entry (p+1) rfl ((T.d p).f _ b) := d_entry_cycle T g _ hb
  obtain ⟨z,hz,e⟩ := (hx.sub (inFil_entry _ _ (i := i) rfl ((T.d p).f _ b))).clear
    (by simpa) g
  refine ⟨w+z, (inFil_entry _ _ _ _).add (hz.mono (by omega)), ?_⟩
  rw [map_add, ← sub_sub, dw]
  exact e

/-- Completeness. -/
lemma complete (p : ℕ) (z : ℕ → T.tot.E i) (h : ∀ n, InFil (p+n) (z (n+1)-z n)) :
    ∃ y, ∀ n, InFil (p+n) (y - z n) := by
  have aux (n q : ℕ) (hq : q < p+n) (m : ℕ) (hm : n ≤ m) :
      eval q (z m) = eval q (z n) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact h m q (by omega)
  refine ⟨T.pack (fun q => eval q (z (q+1))), ?_⟩
  intro n q hq
  rw [map_sub, eval_pack, sub_eq_zero,
    ← aux n q hq (max n (q+1)) (by omega),
    aux (q+1) q (by omega) (max n (q+1)) (by omega)]

lemma separated (p : ℕ) (h : ∀ n, InFil (p+n) x) : x = 0 := by
  apply tot_ext; intro q
  rw [h (q+1) q (by omega), map_zero]

lemma InFil.primitive (hx : InFil (p+1) x) (hc : T.tot.Cycle x)
    (he : ∀ q ≥ p, Function.Exact ((T.d q).H (vdeg i (q+1))) ((T.d (q+1)).H _))
    (g : j+1=i) :
    ∃ z, InFil p z ∧ T.tot.d g z = x := by
  let S (n : ℕ) := {z : T.tot.E j // InFil (p+n+1) (x - T.tot.d g z)}
  let s0 : S 0 := ⟨0, by simpa⟩
  have step (n : ℕ) (s : S n) : ∃ t : S (n+1), InFil (p+n) (t.1 - s.1) := by
    obtain ⟨w,hw,h⟩ := s.2.clear_succ (hc.sub (cycle_d ..)) (he _ (by omega)) g
    refine ⟨⟨s.1+w, ?_⟩, by simpa⟩
    rw [map_add, ← sub_sub]
    exact h
  choose f hf using step
  let z (n : ℕ) : S n := Nat.rec s0 f n
  obtain ⟨y,hy⟩ := complete p (fun n => (z n).1) (fun n => hf n (z n))
  refine ⟨y, ?_, ?_⟩
  · have h : InFil p (y-0) := hy 0
    simpa using h
  · symm
    rw [← sub_eq_zero]
    apply separated p
    intro n
    have h := ((z n).2.mono (Nat.le_succ _)).sub ((hy n).d g)
    rw [map_sub, sub_sub_sub_cancel_right] at h
    exact h

lemma InFil.primitive' (hx : InFil p x) (hc : T.tot.Cycle x)
    (hb : (X p).Bdry (eval p x))
    (he : ∀ q ≥ p, Function.Exact ((T.d q).H (vdeg i (q+1))) ((T.d (q+1)).H _))
    (g : j+1=i) :
    ∃ z, InFil p z ∧ T.tot.d g z = x := by
  obtain ⟨w,hw,h⟩ := hx.clear hb g
  obtain ⟨z,hz,e⟩ := h.primitive (hc.sub (cycle_d ..)) he g
  exact ⟨z+w, hz.add hw, by rw [map_add, e, sub_add_cancel]⟩

lemma lift_leading (T : Tower X) {p : ℕ} (h : j = vdeg i p)
    {a : (X p).E j} (ha : (X p).Cycle a) (hb : (X (p+1)).Bdry ((T.d p).f _ a))
    (he : ∀ q ≥ p+1, Function.Exact ((T.d q).H (vdeg (i+1) (q+1))) ((T.d (q+1)).H _)) :
    ∃ x : T.tot.E i, InFil p x ∧ T.tot.Cycle x ∧ eval p x = (X p).reindex h a := by
  have e := T.d_entry_cycle rfl h ha
  have hy : InFil (p+1) (T.tot.d rfl (T.entry p h a)) := e ▸ inFil_entry _ _ _ _
  obtain ⟨z,hz,ez⟩ := hy.primitive' (cycle_d ..) (by simpa [e]) he (rfl (a := i+1))
  refine ⟨T.entry p h a - z, (inFil_entry _ _ _ _).sub (hz.mono (by omega)), ?_, ?_⟩
  · rw [Cycle, map_sub, ez, sub_self]
  · simp [hz p (by omega)]

/-! ## Edge and column criteria -/

variable (T)

lemma edge_injective (i : ℤ)
    (he : ∀ q, Function.Exact ((T.d q).H (vdeg i (q+1))) ((T.d (q+1)).H _)) :
    Function.Injective (T.π.H i) := by
  rw [Cx.Hom.H_inj_iff]
  intro x hx hb
  rw [π_f_apply, bdry_reindex] at hb
  obtain ⟨z,_,e⟩ := inFil_bot.primitive' hx hb (fun q _ => he q) (sub_add_cancel i 1)
  exact ⟨z,e⟩

lemma edge_exact (i : ℤ)
    (he : ∀ q ≥ 1, Function.Exact ((T.d q).H (vdeg (i+1) (q+1))) ((T.d (q+1)).H _)) :
    Function.Exact (T.π.H i) ((T.d 0).H i) := by
  intro a
  constructor
  · obtain ⟨b,hb,rfl⟩ := cl_surj a
    rw [Cx.Hom.H_cl _ hb, cl_eq_zero (hb.map _)]
    intro h
    obtain ⟨x,_,hx,e⟩ := T.lift_leading (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega) : i = vdeg i 0) hb h he
    exact ⟨T.tot.cl x, by simp [hx,e]⟩
  · rintro ⟨_,rfl⟩; simp

lemma exact_H_subsingleton (p : ℕ) (h : Subsingleton ((X (p+1)).H i)) :
    Function.Exact ((T.d p).H i) ((T.d (p+1)).H i) :=
  fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, by rintro ⟨_,rfl⟩; simp⟩

lemma edge_low (i : ℤ) (h : ∀ p j, j < i → Subsingleton ((X p).H j)) :
    Function.Injective (T.π.H i) ∧ Function.Exact (T.π.H i) ((T.d 0).H i) :=
  ⟨T.edge_injective i (fun _ => T.exact_H_subsingleton _ (h _ _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)))),
   T.edge_exact i (fun _ _ => T.exact_H_subsingleton _ (h _ _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))))⟩

lemma exact_of_columns (i : ℤ) (h : ∀ p, Subsingleton ((X p).H (vdeg i p))) :
    Subsingleton (T.tot.H i) := by
  have h0 := h 0
  rw [show vdeg i 0 = i by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)] at h0
  exact ⟨fun _ _ => T.edge_injective i (fun _ => T.exact_H_subsingleton _ (h _))
    (Subsingleton.elim ..)⟩

lemma acyclic_of_columns (h : ∀ p, (X p).Acyclic) : T.tot.Acyclic :=
  fun i => T.exact_of_columns i (fun p => h p _)

lemma qiso_aug_of_column_cohomology {Z : Cx} (a : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X 0))) (w : (T.d 0).comp a = 0)
    (hi : ∀ i, Function.Injective (a.H i))
    (hz : ∀ i, Function.Exact (a.H i) ((T.d 0).H i))
    (hs : ∀ p i, Function.Exact ((T.d p).H i) ((T.d (p+1)).H i)) :
    (T.aug a w).Qiso := by
  intro i
  have e x : T.π.H i ((T.aug a w).H i x) = a.H i x := by
    simpa [-π_aug] using Cx.Hom.congr_H (π_aug a w) x
  constructor
  · intro x y h
    exact hi i (by rw [← e, ← e, h])
  · intro y
    obtain ⟨x,hx⟩ := (hz i _).mp (T.d_π_H y)
    exact ⟨x, T.edge_injective i (fun _ => hs _ _) ((e x).trans hx)⟩

variable {T}

lemma Hom.qiso_tot (f : T.Hom U) (h : ∀ p, (f.app p).Qiso) : f.tot.Qiso := by
  rw [← Cx.fiber.acyclic_iff]
  intro i
  have := f.fiber.acyclic_of_columns (fun p => Cx.fiber.acyclic_iff.mpr (h p)) i
  exact ⟨fun _ _ => (iso_qiso f.totFiber i).1 (Subsingleton.elim ..)⟩

/-! ## Clearing high columns -/

/-- Supported in columns 0 to p. -/
def Ends (p : ℕ) (x : T.tot.E i) : Prop := ∀ q, p < q → eval q x = 0

lemma Ends.mono (hx : Ends p x) (hle : p ≤ q) : Ends q x :=
  fun _ h => hx _ (hle.trans_lt h)

lemma ends_iff : Ends p x ↔ Ends (p+1) x ∧ eval (p+1) x = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h _ (by omega)⟩, ?_⟩
  rintro ⟨h,e⟩ q hq
  obtain rfl|hne := eq_or_ne q (p+1)
  · exact e
  · exact h _ (by omega)

@[simp] lemma ends_zero : Ends p (0 : T.tot.E i) := fun _ _ => map_zero _

lemma Ends.sub (hx : Ends p x) (hy : Ends p y) : Ends p (x-y) :=
  fun q hq => by rw [map_sub, hx q hq, hy q hq, sub_zero]

lemma ends_entry (T : Tower X) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    Ends p (T.entry p h x) :=
  fun _ hq => eval_entry_ne hq.ne' h x

lemma Ends.d (hx : Ends p x) (g : i+1=j) : Ends (p+1) (T.tot.d g x) := by
  intro q hq
  cases q with
  | zero => omega
  | succ q => simp [hx q (by omega), hx (q+1) (by omega)]

lemma Ends.leading (hx : Ends p x) (g : i+1=j) (hd : Ends p (T.tot.d g x)) :
    (T.d p).f _ (eval p x) = 0 := by
  simpa [hx (p+1)] using hd (p+1) (by omega)

lemma Ends.clear (hx : Ends (p+1) x) (hd : Ends (p+1) (T.tot.d rfl x))
    (he : Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) (g : j+1=i) :
    ∃ z, Ends p z ∧ Ends p (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := (he _).mp (hx.leading _ hd)
  have hz := T.ends_entry p (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega) : vdeg i (p+1) = vdeg j p) a
  refine ⟨_, hz, ends_iff.mpr ⟨hx.sub (hz.d g), ?_⟩⟩
  simp [ha]

lemma Ends.reduce (hx : Ends q x) (hd : Ends p (T.tot.d rfl x))
    (he : ∀ r ≥ p, Function.Exact ((T.d r).f (vdeg i (r+1))) ((T.d (r+1)).f _)) (g : j+1=i) :
    ∃ z, Ends p (x - T.tot.d g z) := by
  induction q generalizing x with
  | zero =>
    exact ⟨0, by simpa using hx.mono (Nat.zero_le p)⟩
  | succ q ih =>
    rcases le_or_gt p q with h|h
    · obtain ⟨w,_,hw⟩ := hx.clear (hd.mono (by omega)) (he q h) g
      obtain ⟨z,hz⟩ := ih hw (by simpa)
      exact ⟨w+z, by rwa [map_add, ← sub_sub]⟩
    · exact ⟨0, by simpa using hx.mono h⟩

def FiniteDiagonal (X : ℕ → Cx) (i : ℤ) : Prop :=
  ∃ b, ∀ p > b, Subsingleton ((X p).E (vdeg i p))

lemma FiniteDiagonal.ends (hf : FiniteDiagonal X i) (x : T.tot.E i) : ∃ p, Ends p x := by
  obtain ⟨b,hb⟩ := hf
  exact ⟨b, fun _ h => (hb _ h).allEq ..⟩

lemma finiteDiagonal_of_isGE {b : ℤ} (hb : ∀ p, (X p).IsGE b) (i : ℤ) : FiniteDiagonal X i :=
  ⟨(i-b).toNat, fun _ _ => hb _ _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))⟩

lemma exact_of_rows (T : Tower X) (i : ℤ) (hf : FiniteDiagonal X i)
    (hz : Function.Injective ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    Subsingleton (T.tot.H i) := by
  rw [exact_iff]
  intro x hx
  obtain ⟨p,hp⟩ := hf.ends x
  obtain ⟨z,hy⟩ := hp.reduce (p := 0) (by rw [hx.d_zero]; exact ends_zero)
    (fun p _ => he p) (sub_add_cancel i 1)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  apply tot_ext; intro q
  rw [map_zero]
  cases q with
  | zero =>
    rw [← show vdeg i 0 = i by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)] at hz
    apply hz
    rw [hy.leading rfl (by simp [hx.d_zero]), map_zero]
  | succ q => exact hy _ (by omega)

/-! ## Horizontal augmentations -/

section
variable {Z : Cx} (a : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X 0))) (w : (T.d 0).comp a = 0)

lemma injective_aug (hi : Function.Injective (a.f i)) : Function.Injective ((T.aug a w).f i) := by
  intro b c e
  apply hi
  rw [← π_aug a w, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]

lemma ends_aug (b : Z.E i) : Ends 0 ((T.aug a w).f i b) := by rw [aug_f_apply]; exact ends_entry _ _ _ _

lemma lift_aug (hd : Ends 0 (T.tot.d rfl x)) (hf : FiniteDiagonal X i)
    (hz : Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    ∃ b, T.tot.Bdry (x - (T.aug a w).f i b) := by
  obtain ⟨p,hp⟩ := hf.ends x
  obtain ⟨z,hy⟩ := hp.reduce hd (fun p _ => he p) (sub_add_cancel i 1)
  let y := x - T.tot.d (sub_add_cancel i 1) z
  have e := hy.leading rfl (by simpa)
  obtain ⟨b,hb⟩ := (hz (T.π.f i y)).mp (by rw [π_f_apply, Cx.Hom.f_reindex, e, map_zero])
  have hy' : (T.aug a w).f i b = y := by
    apply tot_ext; intro q
    cases q with
    | zero => simp [hb]
    | succ q => rw [ends_aug a w b _ (by omega), hy _ (by omega)]
  exact ⟨b, z, by rw [hy']; simp [y]⟩

lemma surj_aug_H (i : ℤ) (hf : FiniteDiagonal X i)
    (hi : Function.Injective (a.f (i+1))) (hz : Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    Function.Surjective ((T.aug a w).H i) := by
  rw [Cx.Hom.H_surj_iff]
  intro x hx
  obtain ⟨b,hb⟩ := lift_aug a w (x := x) (by simp [hx.d_zero]) hf hz he
  refine ⟨b, ?_, by simpa using hb.neg⟩
  have e := hb.cycle.d_zero rfl
  rw [map_sub, hx.d_zero, (T.aug a w).comm, sub_eq_zero] at e
  exact injective_aug a w hi (by rw [← e, map_zero])

lemma inj_aug_H (g : i+1=j) (hf : FiniteDiagonal X i)
    (hi : Function.Injective (a.f j)) (hz : Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    Function.Injective ((T.aug a w).H j) := by
  subst j
  rw [Cx.Hom.H_inj_iff]
  intro b _ hb
  obtain ⟨x,hx⟩ := hb.exists_d_eq rfl
  obtain ⟨c,hc⟩ := lift_aug a w (x := x) (by rw [hx]; exact ends_aug a w b) hf hz he
  have e := hc.cycle.d_zero rfl
  rw [map_sub, hx, (T.aug a w).comm, sub_eq_zero] at e
  exact (bdry_iff rfl _).mpr ⟨c, injective_aug a w hi e.symm⟩

lemma qiso_aug_finite (hf : ∀ i, FiniteDiagonal X i)
    (hi : ∀ i, Function.Injective (a.f i))
    (hz : ∀ i, Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p i, Function.Exact ((T.d p).f i) ((T.d (p+1)).f i)) :
    (T.aug a w).Qiso := fun i =>
  ⟨inj_aug_H a w (sub_add_cancel i 1) (hf _) (hi _) (hz _) (fun _ => he _ _),
   surj_aug_H a w i (hf _) (hi _) (hz _) (fun _ => he _ _)⟩

lemma qiso_aug {b : ℤ} (hb : ∀ p, (X p).IsGE b)
    (hi : ∀ i, Function.Injective (a.f i))
    (hz : ∀ i, Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p i, Function.Exact ((T.d p).f i) ((T.d (p+1)).f i)) :
    (T.aug a w).Qiso :=
  qiso_aug_finite a w (finiteDiagonal_of_isGE hb) hi hz he

end

/-! ## Horizontal and vertical homotopies -/

/-- A row-wise homotopy by vertical cochain maps. -/
structure RowHomotopy (f g : T.Hom U) where
  s (p : ℕ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X (p+1)) (Y p))
  zero : (s 0).comp (T.d 0) = f.app 0 - g.app 0
  succ (p : ℕ) : (s (p+1)).comp (T.d (p+1)) =
    f.app (p+1) - g.app (p+1) - (U.d p).comp (s p)

/-- A column-wise homotopy compatible with horizontal transitions. -/
structure ColHomotopy (f g : T.Hom U) where
  app (p : ℕ) : Homotopy (f.app p) (g.app p)
  comm (p : ℕ) (i : ℤ) (x : (X p).E i) :
    (app (p+1)).s i ((T.d p).f i x) = (U.d p).f _ ((app p).s i x)

variable {f g : T.Hom U}

def RowHomotopy.tot (H : RowHomotopy f g) : Homotopy f.tot g.tot where
  s _ := U.packAdd fun p => ((Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp
    (((H.s p).f _).comp (eval (p+1)))
  s_d h x := by
    apply tot_ext; intro p
    cases p with
    | zero =>
      have e := Cx.Hom.congr_f H.zero (eval 0 x)
      simp at e
      simp [e, -OAI.NumberTheory.Transcendence.projb136p1, ← Cx.Hom.comm]
    | succ p =>
      have e := Cx.Hom.congr_f (H.succ p) (eval (p+1) x)
      simp at e
      simp [e, -OAI.NumberTheory.Transcendence.projb136p1, ← Cx.Hom.comm]
      rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]

def ColHomotopy.tot (H : ColHomotopy f g) : Homotopy f.tot g.tot where
  s _ := U.packAdd fun p => sign p • (((Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp
    (((H.app p).s _).comp (eval p)))
  s_d h x := by
    apply tot_ext; intro p
    cases p <;> simp [H.comm, Homotopy.s_d, smul_sub]
    rw [sub_right_comm, sub_sub]

@[simp] lemma RowHomotopy.eval_tot_s (H : RowHomotopy f g) (p : ℕ) (x : T.tot.E i) :
    eval p (H.tot.s _ x) =
      (Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((H.s p).f _ (eval (p+1) x)) := rfl

@[simp] lemma ColHomotopy.eval_tot_s (H : ColHomotopy f g) (p : ℕ) (x : T.tot.E i) :
    eval p (H.tot.s _ x) =
      sign p • (Y p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((H.app p).s _ (eval p x)) := rfl

/-! ## Splittings -/

variable {Z : Cx}

/-- Horizontal splitting of an augmented tower; use in conjunction with
`w : (T.d 0).comp a = 0`. -/
structure Splitting (T : Tower X) (a : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X 0))) where
  r : (OAI.NumberTheory.Transcendence.Cx.Hom (X 0) (Z))
  s (p : ℕ) : (OAI.NumberTheory.Transcendence.Cx.Hom (X (p+1)) (X p))
  retract : r.comp a = Cx.Hom.id _
  zero : (s 0).comp (T.d 0) = Cx.Hom.id _ - a.comp r
  succ (p : ℕ) : (s (p+1)).comp (T.d (p+1)) = Cx.Hom.id _ - (T.d p).comp (s p)

/-- Tower map from edge of source into augmentation of target. -/
def edgeMap (a : (OAI.NumberTheory.Transcendence.Cx.Hom (X 0) (Y 0))) (w : (U.d 0).comp a = 0) : T.Hom U where
  app
    | 0 => a
    | _+1 => 0
  comm
    | 0 => w.trans (Cx.Hom.zero_comp _).symm
    | _+1 => (Cx.Hom.comp_zero _).trans (Cx.Hom.zero_comp _).symm

@[simp] lemma edgeMap_app_zero (a : (OAI.NumberTheory.Transcendence.Cx.Hom (X 0) (Y 0))) (w : (U.d 0).comp a = 0) :
    (edgeMap (T := T) a w).app 0 = a := rfl
@[simp] lemma edgeMap_app_succ (a : (OAI.NumberTheory.Transcendence.Cx.Hom (X 0) (Y 0))) (w : (U.d 0).comp a = 0) (p : ℕ) :
    (edgeMap (T := T) a w).app (p+1) = 0 := rfl

lemma tot_edgeMap (a : (OAI.NumberTheory.Transcendence.Cx.Hom (X 0) (Y 0))) (w : (U.d 0).comp a = 0) :
    (edgeMap a w).tot = (U.aug a w).comp T.π := by
  apply Cx.Hom.ext; intro i x; apply tot_ext; intro p
  cases p <;> simp

namespace Splitting

variable {a : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X 0))} (H : T.Splitting a) (w : (T.d 0).comp a = 0)

def retractTot : (OAI.NumberTheory.Transcendence.Cx.Hom (T.tot) (Z)) := H.r.comp T.π

@[simp] lemma retractTot_aug : H.retractTot.comp (T.aug a w) = Cx.Hom.id _ := by
  rw [retractTot, Cx.Hom.comp_assoc, π_aug, H.retract]

def rowHomotopy (w : (T.d 0).comp a = 0) :
    RowHomotopy (Hom.id T) (edgeMap (a.comp H.r)
     (by rw [← Cx.Hom.comp_assoc, w, Cx.Hom.zero_comp])) where
  s := H.s
  zero := H.zero
  succ p := by simp [H.succ]

def homotopy :
    Homotopy (Cx.Hom.id _) ((T.aug a w).comp H.retractTot) :=
  (H.rowHomotopy w).tot.trans (Homotopy.ofEq (by
    rw [tot_edgeMap, retractTot]
    apply Cx.Hom.ext; intro i x; simp))

@[simp] lemma eval_homotopy_s (p : ℕ) (x : T.tot.E i) :
    eval p ((H.homotopy w).s _ x) =
      (X p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((H.s p).f _ (eval (p+1) x)) := by
  simp [homotopy, Homotopy.trans, Homotopy.ofEq, rowHomotopy]

include H

lemma qiso_aug : (T.aug a w).Qiso := by
  intro i
  refine Function.bijective_iff_has_inverse.mpr ⟨H.retractTot.H i, ?_, ?_⟩
  · intro z
    simpa [-retractTot_aug] using Cx.Hom.congr_H (H.retractTot_aug w) z
  · intro x
    simpa using DFunLike.congr_fun ((H.homotopy w).H_eq i).symm x

lemma injective (i : ℤ) : Function.Injective (a.f i) :=
  Function.LeftInverse.injective (g := H.r.f i) fun z => Cx.Hom.congr_f H.retract z

include w in
lemma exact_zero (i : ℤ) : Function.Exact (a.f i) ((T.d 0).f i) := by
  intro x
  constructor
  · intro hx
    refine ⟨H.r.f _ x, (sub_eq_zero.mp ?_).symm⟩
    simpa [hx] using Cx.Hom.congr_f H.zero.symm x
  · rintro ⟨z,rfl⟩
    exact Cx.Hom.congr_f w z

lemma exact_succ (p : ℕ) (i : ℤ) : Function.Exact ((T.d p).f i) ((T.d (p+1)).f i) := by
  intro x
  constructor
  · intro hx
    refine ⟨(H.s p).f _ x, (sub_eq_zero.mp ?_).symm⟩
    simpa [hx] using Cx.Hom.congr_f (H.succ p).symm x
  · rintro ⟨_,rfl⟩; simp

end Splitting
end OAI.NumberTheory.Transcendence.Cx.Tower

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.QisoLE
section

/-!
# Quasi-isomorphisms through a degree

`f.QisoLE b` means isomorphism on cohomology up to and including b.

Tower comparison lemmas with diagonal hypotheses (using completed
product totalization, no boundedness condition).
-/

section

namespace OAI.NumberTheory.Transcendence.Cx

section

variable {X : Cx} {Y : Cx} {Z : Cx} {b : ℤ}

namespace Hom

/-- Quasi-isomorphism through degree b. -/
def QisoLE (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (b : ℤ) : Prop :=
  ∀ i ≤ b, Function.Bijective (f.H i)

variable {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))}

lemma Qiso.qisoLE (h : f.Qiso) (b : ℤ) : f.QisoLE b := fun i _ => h i

namespace QisoLE

lemma mono (h : f.QisoLE b) {a : ℤ} (e : a ≤ b) : f.QisoLE a :=
  fun i hi => h i (hi.trans e)

lemma comp (hg : g.QisoLE b) (hf : f.QisoLE b) : (g.comp f).QisoLE b := by
  intro i hi; rw [comp_H]; exact (hg i hi).comp (hf i hi)

lemma cancel_left (hg : g.QisoLE b) (h : (g.comp f).QisoLE b) : f.QisoLE b := by
  intro i hi
  apply ((hg i hi).of_comp_iff' _).mp
  simpa only [comp_H] using! h i hi

lemma cancel_right (hf : f.QisoLE b) (h : (g.comp f).QisoLE b) : g.QisoLE b := by
  intro i hi
  apply (Function.Bijective.of_comp_iff _ (hf i hi)).mp
  simpa only [comp_H] using! h i hi

end QisoLE

lemma injective_H_of (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) {i j : ℤ} (h : i+1=j)
    (hs : Function.Surjective (f.f i)) (hi : Function.Injective (f.f j)) :
    Function.Injective (f.H j) := by
  rw [H_inj_iff]
  intro x _ hx
  obtain ⟨y,w⟩ := hx.exists_d_eq h
  obtain ⟨z,rfl⟩ := hs y
  exact (bdry_iff h _).mpr ⟨z, hi (by rw [← f.comm, w])⟩

lemma surjective_H_of (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) {i j : ℤ} (h : i+1=j)
    (hs : Function.Surjective (f.f i)) (hi : Function.Injective (f.f j)) :
    Function.Surjective (f.H i) := by
  rw [H_surj_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨y, (cycle_iff h _).mpr (hi (by rw [← f.comm, hx.d_zero, map_zero])), by simp⟩

end Hom

lemma fiber.H_zero_iff {i j : ℤ} (h : i+1=j) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) :
    Subsingleton ((fiber f).H j) ↔ Function.Surjective (f.H i) ∧ Function.Injective (f.H j) :=
  ⟨fun hv => ⟨surj_of_exact_zero ((les f).right h) hv, inj_of_exact_zero ((les f).mid _) hv⟩,
   fun hs => zero_of_exact_surj_inj ((les f).right h) ((les f).left h) ((les f).mid j) hs.1 hs.2⟩

lemma Hom.QisoLE.fiber_H_zero {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} (hf : f.QisoLE b) (j) (hj : j ≤ b) :
    Subsingleton ((fiber f).H j) :=
  (fiber.H_zero_iff (sub_add_cancel j 1) f).mpr ⟨(hf _ (by omega)).2, (hf j hj).1⟩

end

namespace Tower.Hom

open CategoryTheory

variable {X : ℕ → Cx} {Y : ℕ → Cx}
variable {T : Tower X} {U : Tower Y}
variable (f : T.Hom U)

lemma π_totFiber :
    f.fiber.π.comp f.totFiber.hom = Cx.fiber.map T.π U.π (π_tot f).symm := by
  apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext
  all_goals simp

lemma tot_fiber_H_zero (i)
    (h : ∀ p, Subsingleton ((Cx.fiber (f.app p)).H (vdeg i p))) :
    Subsingleton ((Cx.fiber f.tot).H i) := by
  have := f.fiber.exact_of_columns i h
  exact (iso_qiso f.totFiber i).1.subsingleton

lemma injective_tot_H (i)
    (hs : ∀ p, Function.Surjective ((f.app p).H (vdeg (i-1) p)))
    (hi : ∀ p, Function.Injective ((f.app p).H (vdeg i p))) :
    Function.Injective (f.tot.H i) :=
  inj_of_exact_zero ((Cx.fiber.les _).mid i)
    (f.tot_fiber_H_zero i fun p => (Cx.fiber.H_zero_iff (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) _).mpr ⟨hs p, hi p⟩)

lemma lift_tot_H {i} (y : U.tot.H i)
    (h0 : ∃ x, (f.app 0).H i x = U.π.H i y)
    (h : ∀ p, Subsingleton ((Cx.fiber (f.app (p+1))).H (vdeg (i+1) (p+1)))) :
    ∃ x, f.tot.H i x = y := by
  apply ((Cx.fiber.les _).right rfl y).mp
  apply (iso_qiso f.totFiber (i+1)).1
  apply f.fiber.edge_injective _ (fun p => f.fiber.exact_H_subsingleton p (h p))
  rw [map_zero, map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, π_totFiber,
    ← Cx.fiber.naturality]
  exact ((Cx.fiber.les _).right rfl _).mpr h0

lemma surjective_tot_H (i)
    (hs : ∀ p, Function.Surjective ((f.app p).H (vdeg i p)))
    (hi : ∀ p, Function.Injective ((f.app (p+1)).H (vdeg (i+1) (p+1)))) :
    Function.Surjective (f.tot.H i) := by
  intro y
  have hh := hs 0
  rw [show vdeg i 0 = i by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)] at hh
  exact f.lift_tot_H y (hh _) fun p =>
    (Cx.fiber.H_zero_iff (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) _).mpr ⟨hs _, hi p⟩

lemma qisoLE_tot {b} (h : ∀ p, (f.app p).QisoLE b) : f.tot.QisoLE b :=
  fun i _ =>
    ⟨f.injective_tot_H i (fun p => (h p _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).2) (fun p => (h p _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).1),
     f.surjective_tot_H i (fun p => (h p _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).2) (fun _ => (h _ _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).1)⟩

end Tower.Hom
end OAI.NumberTheory.Transcendence.Cx

end
end
