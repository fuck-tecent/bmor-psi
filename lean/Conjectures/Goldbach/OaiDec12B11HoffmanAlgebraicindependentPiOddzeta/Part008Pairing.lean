import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.Basic
section

section

open CategoryTheory

universe u v w u'

namespace OAI.NumberTheory.Transcendence

/-- A cochain complex of abelian groups. -/
structure Cx where
  /-- Terms. -/
  E : ℤ → AddCommGrpCat.{u}
  /-- Differential. -/
  d {i j} (h : i + 1 = j) : E i →+ E j
  /-- d² = 0. -/
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0

@[simp] alias projb136p0 := Cx.d_d

/-- A cochain map, possibly between universes. -/
structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  /-- Component maps. -/
  f (i : ℤ) : X.E i →+ Y.E i
  /-- Commutation with d. -/
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)

@[simp] alias projb136p1 := Cx.Hom.comm

namespace Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}

namespace Hom

lemma f_injective : Function.Injective (f : ((Cx.Hom X Y)) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {f g : (Cx.Hom (X) (Y))} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))

abbrev id (X : Cx) : (Cx.Hom (X) (X)) where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

def comp (g : (Cx.Hom (Y) (Z))) (f : (Cx.Hom (X) (Y))) : (Cx.Hom (X) (Z)) where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp

@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f (g : (Cx.Hom (Y) (Z))) (f : (Cx.Hom (X) (Y))) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl

@[simp] lemma id_comp (f : (Cx.Hom (X) (Y))) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : (Cx.Hom (X) (Y))) : f.comp (id X) = f := rfl
lemma comp_assoc (h : (Cx.Hom (Z) (W))) (g : (Cx.Hom (Y) (Z))) (f : (Cx.Hom (X) (Y))) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero ((Cx.Hom X Y)) := ⟨⟨0, by simp⟩⟩
instance : Add ((Cx.Hom X Y)) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
instance : Neg ((Cx.Hom X Y)) := ⟨fun f => ⟨-f.f, by simp⟩⟩
instance : Sub ((Cx.Hom X Y)) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
instance : SMul ℕ ((Cx.Hom X Y)) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
instance : SMul ℤ ((Cx.Hom X Y)) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩

instance : AddCommGroup ((Cx.Hom X Y)) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_f (i : ℤ) : (0 : (Cx.Hom (X) (Y))).f i = 0 := rfl
@[simp] lemma add_f (f g : (Cx.Hom (X) (Y))) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : (Cx.Hom (X) (Y))) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : (Cx.Hom (X) (Y))) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : (Cx.Hom (X) (Y))) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : (Cx.Hom (X) (Y))) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

@[simp] lemma comp_zero (g : (Cx.Hom (Y) (Z))) : g.comp (0 : (Cx.Hom (X) (Y))) = 0 := by apply Cx.Hom.ext; intro i x; simp
@[simp] lemma zero_comp (f : (Cx.Hom (X) (Y))) : (0 : (Cx.Hom (Y) (Z))).comp f = 0 := by apply Cx.Hom.ext; intro i x; simp
lemma add_comp (g h : (Cx.Hom (Y) (Z))) (f : (Cx.Hom (X) (Y))) :
    (g + h).comp f = g.comp f + h.comp f := by apply Cx.Hom.ext; intro i x; simp
lemma comp_add (g : (Cx.Hom (Y) (Z))) (f h : (Cx.Hom (X) (Y))) :
    g.comp (f + h) = g.comp f + g.comp h := by apply Cx.Hom.ext; intro i x; simp

end Hom

instance : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : Preadditive Cx := {
  homGroup _ _ := Hom.instAddCommGroup
  , add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f }

@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl

lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = g.comp f := rfl

section
variable {Y : Cx.{u}}

lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h

-- Syntactic variants of simp lemmas; allow `(Cx.Hom X Y)` or `X ⟶ Y`.
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

end

variable {i j k : ℤ}

/-- Cocycles in `X.E i`. -/
def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
/-- Coboundaries in `X.E i`. -/
def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x

lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl

lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl

lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx

lemma Bdry.exists_d_eq {x : X.E j} (hx : X.Bdry x) (h : i + 1 = j) : ∃ y, X.d h y = x :=
  (bdry_iff h x).mp hx

lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..

@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..

def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range

@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl

section
variable {x y : X.E i}

@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem

lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n

@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem

lemma Bdry.add (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x + y) := (X.boundaries i).add_mem hx hy
lemma Bdry.sub (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x - y) := (X.boundaries i).sub_mem hx hy
lemma Bdry.neg (hx : X.Bdry x) : X.Bdry (-x) := (X.boundaries i).neg_mem hx
lemma Bdry.zsmul (hx : X.Bdry x) (n : ℤ) : X.Bdry (n • x) := (X.boundaries i).zsmul_mem hx n

lemma Cycle.map (hx : X.Cycle x) (f : (Cx.Hom (X) (Y))) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]

lemma Bdry.map (hx : X.Bdry x) (f : (Cx.Hom (X) (Y))) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..

end

end Cx
end OAI.NumberTheory.Transcendence

end

section
noncomputable section

open CategoryTheory
universe u v w u'

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}

namespace HCore

def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)

abbrev grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance

local instance fieldb136p2 : OAI.projectionType (@grp) := @grp

def map (f : (Cx.Hom (X) (Y))) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)

lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl

abbrev reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }

abbrev group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat

end HCore

/-- Cohomology group (concrete cycles modulo boundaries). -/
def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)

def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _

/-- Class in cohomology, for cocycles. Off cocycles we put 0 by convention
(this default lets us rewrite the argument of `cl` without dependent rewrites). -/
def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0

lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dite_eq_left hx]

@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]

lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩

lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _

@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero

@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)

section
variable {x y : X.E i}

@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩

@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩

lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]

end

section
variable {A : Type*} [AddCommGroup A]

/-- Constructing maps out of cohomology. -/
def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)

@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl

lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  ext a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx

end

-- Smooth `simp` side conditions involving Cycle.
@[simp] alias projb136p3 := Cycle.map
@[simp] alias projb136p4 := Cycle.add
@[simp] alias projb136p5 := Cycle.sub
@[simp] alias projb136p6 := Cycle.neg
@[simp] alias projb136p7 := Cycle.zsmul

namespace Hom

/-- Map induced in cohomology. -/
def H (f : (Cx.Hom (X) (Y))) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i

@[simp] lemma H_cl (f : (Cx.Hom (X) (Y))) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl

@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma comp_H (g : (Cx.Hom (Y) (Z))) (f : (Cx.Hom (X) (Y))) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma zero_H (i : ℤ) : (0 : (Cx.Hom (X) (Y))).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma add_H (f g : (Cx.Hom (X) (Y))) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]

def HAdd (X : Cx) (Y : Cx) (i : ℤ) : ((Cx.Hom X Y)) →+ (X.H i →+ Y.H i) where
  toFun f := f.H i
  map_zero' := zero_H i
  map_add' f g := add_H f g i

@[simp] lemma HAdd_apply (i : ℤ) (f : (Cx.Hom (X) (Y))) : HAdd X Y i f = f.H i := by
  unfold HAdd; rfl

@[simp] lemma sub_H (f g : (Cx.Hom (X) (Y))) (i : ℤ) : (f - g).H i = f.H i - g.H i :=
  map_sub (HAdd X Y i) f g

@[simp] lemma neg_H (f : (Cx.Hom (X) (Y))) (i : ℤ) : (-f).H i = -f.H i :=
  map_neg (HAdd X Y i) f

end Hom

section
variable {Y Z : Cx.{u}}

@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i
@[simp] lemma sub_H (f g : X ⟶ Y) (i : ℤ) : (f - g).H i = f.H i - g.H i := Hom.sub_H f g i
@[simp] lemma neg_H (f : X ⟶ Y) (i : ℤ) : (-f).H i = -f.H i := Hom.neg_H f i

end

/-- Vanishing in low chain degrees. -/
def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)

/-- Vanishing in high chain degrees. -/
def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)

def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b

def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)

lemma exact_iff : Subsingleton (X.H i) ↔ ∀ x : X.E i, X.Cycle x → X.Bdry x := by
  constructor
  · intro _ x hx
    exact (cl_eq_zero hx).mp (Subsingleton.elim _ _)
  · intro h
    suffices hz : ∀ a : X.H i, a = 0 from
      ⟨fun a b => (hz a).trans (hz b).symm⟩
    intro a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    exact (cl_eq_zero hx).mpr (h x hx)

instance [Subsingleton (X.E i)] : Subsingleton (X.H i) := by
  rw [exact_iff]
  intro x _
  rw [Subsingleton.elim x 0]
  exact bdry_zero

namespace Hom

/-- A quasi-isomorphism. -/
def Qiso (f : (Cx.Hom (X) (Y))) : Prop := ∀ i, Function.Bijective (f.H i)

@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id

lemma Qiso.comp {f : (Cx.Hom (X) (Y))} {g : (Cx.Hom (Y) (Z))} (hg : g.Qiso) (hf : f.Qiso) :
    (g.comp f).Qiso := by
  intro i; rw [comp_H]; exact (hg i).comp (hf i)

lemma Qiso.cancel_left {f : (Cx.Hom (X) (Y))} {g : (Cx.Hom (Y) (Z))} (hg : g.Qiso)
    (hc : (g.comp f).Qiso) : f.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff' (hg i) _).mp hc

lemma Qiso.cancel_right {f : (Cx.Hom (X) (Y))} {g : (Cx.Hom (Y) (Z))} (hf : f.Qiso)
    (hc : (g.comp f).Qiso) : g.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff _ (hf i)).mp hc

lemma H_inj_iff (f : (Cx.Hom (X) (Y))) (i : ℤ) :
    Function.Injective (f.H i) ↔
    ∀ x, X.Cycle x → Y.Bdry (f.f i x) → X.Bdry x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx hfx
    rw [← cl_eq_zero hx]
    apply h
    rw [H_cl _ hx]
    exact (cl_eq_zero (hx.map _)).mpr hfx
  · intro h a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_zero hx, cl_eq_zero (hx.map _)]
    exact h x hx

lemma H_surj_iff (f : (Cx.Hom (X) (Y))) (i : ℤ) :
    Function.Surjective (f.H i) ↔
    ∀ y, Y.Cycle y → ∃ x, X.Cycle x ∧ Y.Bdry (f.f i x - y) := by
  constructor
  · intro h y hy
    obtain ⟨a, ha⟩ := h (Y.cl y)
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy] at ha
    exact ⟨x, hx, ha⟩
  · intro h b
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    obtain ⟨x, hx, he⟩ := h y hy
    refine ⟨X.cl x, ?_⟩
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy]
    exact he

lemma qiso_of_bijective (f : (Cx.Hom (X) (Y))) (h : ∀ i, Function.Bijective (f.f i)) : f.Qiso := by
  intro i
  constructor
  · rw [H_inj_iff]
    rintro x _ ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (h _).2 z
    exact ⟨w, (h _).1 ((f.comm _ w).symm.trans hz)⟩
  · rw [H_surj_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := (h _).2 y
    refine ⟨x, ?_, by simp⟩
    exact (h _).1 (by rw [← f.comm, hy.d_zero, map_zero])

end Hom
end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Actions
section

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

/-- Action of R on a complex. Equivalently an R-module complex. -/
class Scalar (X : Cx) (R : Type*) [Ring R] where
  [inst (i : ℤ) : Module R (X.E i)]
  d_smul {i j : ℤ} (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x

instance (priority := low) fieldb572p1 : OAI.projectionType (@Scalar.inst) := @Scalar.inst

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

section
variable [X.Scalar R]

@[simp] lemma d_smul (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x :=
  Scalar.d_smul ..

/-- Multiplication by a scalar. -/
abbrev smulMap (X : Cx) [X.Scalar R] (r : R) : (Cx.Hom (X) (X)) where
  f _ := {
    toFun := fun x => r • x
    map_zero' := smul_zero _
    map_add' := smul_add _ }
  comm _ _ := d_smul ..

@[simp] lemma smulMap_f_apply (r : R) (x : X.E i) : (X.smulMap r).f i x = r • x := rfl

instance (priority := low) moduleH : Module R (X.H i) := {
  smul r := (X.smulMap r).H i
  smul_add r := map_add _
  smul_zero r := map_zero _
  one_smul x := by
    change (X.smulMap (1 : R)).H i x = x
    rw [show X.smulMap (1 : R) = Hom.id X by apply Cx.Hom.ext; intro i x; simp]
    simp
  mul_smul r s x := by
    have h : X.smulMap (r * s) = (X.smulMap r).comp (X.smulMap s) := by
      apply Cx.Hom.ext; intro i x; simp [mul_smul]
    change (X.smulMap (r * s)).H i x = _
    rw [h, Hom.comp_H]
    rfl
  , add_smul r s x := by
    have h : X.smulMap (r + s) = X.smulMap r + X.smulMap s := by
      apply Cx.Hom.ext; intro i x; simp [add_smul]
    change (X.smulMap (r + s)).H i x = _
    rw [h, Hom.add_H]
    rfl
  zero_smul x := by
    change (X.smulMap (0 : R)).H i x = _
    rw [show X.smulMap (0 : R) = 0 by apply Cx.Hom.ext; intro i x; simp, Hom.zero_H]
    rfl }

end

abbrev scalarInt (X : Cx) : X.Scalar ℤ where
  d_smul _ _ _ := map_zsmul ..

section
variable [X.Scalar R]

@[simp] lemma smulMap_H_apply (r : R) (x : X.H i) : (X.smulMap r).H i x = r • x := rfl

@[simp] lemma Cycle.smul (r : R) {x : X.E i} (hx : X.Cycle x) : X.Cycle (r • x) :=
  hx.map (X.smulMap r)

lemma Bdry.smul (r : R) {x : X.E i} (hx : X.Bdry x) : X.Bdry (r • x) :=
  hx.map (X.smulMap r)

@[simp] lemma cl_smul (r : R) {x : X.E i} (hx : X.Cycle x) : X.cl (r • x) = r • X.cl x :=
  ((X.smulMap r).H_cl hx).symm

instance moduleHComm [X.Scalar S] [SMulCommClass R S (X.E i)] :
    SMulCommClass R S (X.H i) where
  smul_comm r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_comm r s x]

instance moduleHTower [X.Scalar S] [SMul R S] [IsScalarTower R S (X.E i)] :
    IsScalarTower R S (X.H i) where
  smul_assoc r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_assoc r s x]

end

def dLinear (X : Cx) (R : Type*) [Ring R] [X.Scalar R] (h : i + 1 = j) :
    X.E i →ₗ[R] X.E j where
  __ := X.d h
  map_smul' := d_smul h

@[simp] lemma dLinear_apply [X.Scalar R] (h : i + 1 = j) (x : X.E i) :
    X.dLinear R h x = X.d h x := rfl

/-- Restriction along a ring map. -/
abbrev compHom (X : Cx) [X.Scalar S] (f : R →+* S) : X.Scalar R where
  inst _ := Module.compHom _ f
  d_smul _ r _ := d_smul _ (f r) _

/-- The endomorphism action. -/
abbrev scalarEnd (X : Cx) : X.Scalar (End X) where
  inst i := {
    smul := fun f x => f.asHom.f i x
    smul_add _ := map_add _
    smul_zero _ := map_zero _
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
    , add_smul _ _ _ := rfl
    zero_smul _ := rfl }
  d_smul _ f _ := f.asHom.comm ..

/-- Action from a ring hom into cochain endomorphisms. -/
abbrev Scalar.ofEnd (f : R →+* End X) : X.Scalar R :=
  letI := X.scalarEnd
  X.compHom f

def smulEnd (X : Cx) (R : Type*) [Ring R] [X.Scalar R] : R →+* End X where
  toFun := fun r => .of (X.smulMap r)
  map_zero' := End.ext (Hom.ext (fun _ _ => zero_smul _ _))
  map_add' _ _ := End.ext (Hom.ext (fun _ _ => add_smul _ _ _))
  map_one' := End.ext (Hom.ext (fun _ _ => one_smul _ _))
  map_mul' _ _ := End.ext (Hom.ext (fun _ _ => mul_smul _ _ _))

@[simp] lemma smulEnd_apply [X.Scalar R] (r : R) :
    (X.smulEnd R r).asHom = X.smulMap r := rfl

lemma Scalar.ext {a b : X.Scalar R}
    (h : @Scalar.inst X R _ a = @Scalar.inst X R _ b) : a = b := by
  cases a; cases b; cases h; rfl

instance [∀ i, Subsingleton (Module R (X.E i))] : Subsingleton (X.Scalar R) :=
  ⟨fun _ _ => Scalar.ext (funext fun _ => Subsingleton.elim _ _)⟩

namespace Hom

/-- A cochain map linear along a ring hom. -/
def Semilinear (f : (Cx.Hom (X) (Y))) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop :=
  ∀ (i : ℤ) (r : R) (x : X.E i), f.f i (r • x) = σ r • f.f i x

def Linear (f : (Cx.Hom (X) (Y))) (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R] : Prop :=
  ∀ (i : ℤ) (r : R) (x : X.E i), f.f i (r • x) = r • f.f i x

variable {f : (Cx.Hom (X) (Y))}

section
variable [X.Scalar R] [Y.Scalar S] {σ : R →+* S}

def fSemilinear (f : (Cx.Hom (X) (Y))) (h : f.Semilinear σ) (i : ℤ) :
    X.E i →ₛₗ[σ] Y.E i where
  __ := f.f i
  map_smul' := h i

@[simp] lemma fSemilinear_apply (h : f.Semilinear σ) (x : X.E i) :
    f.fSemilinear h i x = f.f i x := rfl

lemma Semilinear.H_smul (h : f.Semilinear σ) (r : R) (a : X.H i) :
    f.H i (r • a) = σ r • f.H i a := by
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  rw [← cl_smul _ hx, H_cl _ (hx.smul _), h, cl_smul _ (hx.map _), H_cl _ hx]

def HSemilinear (f : (Cx.Hom (X) (Y))) (h : f.Semilinear σ) (i : ℤ) :
    X.H i →ₛₗ[σ] Y.H i where
  __ := f.H i
  map_smul' := h.H_smul

@[simp] lemma HSemilinear_apply (h : f.Semilinear σ) (x : X.H i) :
    f.HSemilinear h i x = f.H i x := rfl

lemma Semilinear.map_smul (h : f.Semilinear σ) (r : R) (x : X.E i) :
    f.f i (r • x) = σ r • f.f i x := h i r x

lemma Semilinear.comp [Z.Scalar T] {g : (Cx.Hom (Y) (Z))} {τ : S →+* T} {ρ : R →+* T}
    [RingHomCompTriple σ τ ρ] (hg : g.Semilinear τ) (hf : f.Semilinear σ) :
    (g.comp f).Semilinear ρ := by
  intro i r x
  simp [hg.map_smul, hf.map_smul, RingHomCompTriple.comp_apply]

@[simp] lemma semilinear_zero : (0 : (Cx.Hom (X) (Y))).Semilinear σ := by intro i r x; simp

lemma Semilinear.add {g : (Cx.Hom (X) (Y))} (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (f + g).Semilinear σ := by intro i r x; simp [hf.map_smul, hg.map_smul, smul_add]

lemma Semilinear.sub {g : (Cx.Hom (X) (Y))} (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (f - g).Semilinear σ := by intro i r x; simp [hf.map_smul, hg.map_smul, smul_sub]

lemma Semilinear.neg (hf : f.Semilinear σ) : (-f).Semilinear σ := by
  intro i r x; simp [hf.map_smul]

end

section
variable [X.Scalar R] [Y.Scalar R]

lemma Linear.map_smul (h : f.Linear R) (r : R) (x : X.E i) :
    f.f i (r • x) = r • f.f i x := h i r x

lemma Linear.semi (h : f.Linear R) : f.Semilinear (RingHom.id R) := h

def fLinear (f : (Cx.Hom (X) (Y))) (h : f.Linear R) (i : ℤ) : X.E i →ₗ[R] Y.E i :=
  f.fSemilinear h.semi i

@[simp] lemma fLinear_apply (h : f.Linear R) (x : X.E i) : f.fLinear h i x = f.f i x := rfl

lemma Linear.H_smul (h : f.Linear R) (r : R) (a : X.H i) :
    f.H i (r • a) = r • f.H i a :=
  h.semi.H_smul _ _

def HLinear (f : (Cx.Hom (X) (Y))) (h : f.Linear R) (i : ℤ) : X.H i →ₗ[R] Y.H i :=
  f.HSemilinear h.semi i

@[simp] lemma HLinear_apply (h : f.Linear R) (x : X.H i) : f.HLinear h i x = f.H i x := rfl

lemma Linear.comp [Z.Scalar R] {g : (Cx.Hom (Y) (Z))} (hg : g.Linear R) (hf : f.Linear R) :
    (g.comp f).Linear R :=
  hg.semi.comp hf.semi

@[simp] lemma linear_id : (id X).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_zero : (0 : (Cx.Hom (X) (Y))).Linear R := semilinear_zero (σ := RingHom.id R)
lemma Linear.add {g : (Cx.Hom (X) (Y))} (hf : f.Linear R) (hg : g.Linear R) :
    (f + g).Linear R := hf.semi.add hg.semi
lemma Linear.sub {g : (Cx.Hom (X) (Y))} (hf : f.Linear R) (hg : g.Linear R) :
    (f - g).Linear R := hf.semi.sub hg.semi
lemma Linear.neg (hf : f.Linear R) : (-f).Linear R := hf.semi.neg

end

end Hom

variable {C D : Type*} [Category* C] [Category* D]

/-- An R-action on a diagram. -/
class ScalarF (R : Type*) [Ring R] (P : C ⥤ Cx) where
  [scalar (i : C) : (P.obj i).Scalar R]
  linear {i j : C} (f : i ⟶ j) : (P.map f).Linear R

instance (priority := low) fieldb572p3 : OAI.projectionType (@ScalarF.scalar) := @ScalarF.scalar

abbrev ScalarF.comp (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := inferInstanceAs ((P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

@[simp] lemma linear_map (P : C ⥤ Cx) [ScalarF R P] {i j : C} (f : i ⟶ j) :
    (P.map f).Linear R := ScalarF.linear f

/-- A natural transformation between diagrams, possibly in different universes. -/
structure NatX (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) where
  app (i : C) : (Cx.Hom (P.obj i) (Q.obj i))
  naturality {i j : C} (f : i ⟶ j) :
    (Q.map f).comp (app i) = (app j).comp (P.map f)

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}

namespace NatX

lemma naturality_apply (α : NatX P Q) {a b : C} (f : a ⟶ b) (x : (P.obj a).E i) :
    (Q.map f).f i ((α.app a).f i x) = (α.app b).f i ((P.map f).f i x) :=
  congrArg (fun g => g.f i x) (α.naturality f)

lemma app_injective : Function.Injective (app : NatX P Q → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {α β : NatX P Q} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (P : C ⥤ Cx) : NatX P P where
  app _ := Hom.id _
  naturality _ := rfl

def comp (β : NatX Q V) (α : NatX P Q) : NatX P V where
  app i := (β.app i).comp (α.app i)
  naturality f := by rw [← Hom.comp_assoc, β.naturality, Hom.comp_assoc, α.naturality, ← Hom.comp_assoc]

@[simp] lemma id_app (i : C) : (id P).app i = Hom.id _ := rfl
@[simp] lemma comp_app (β : NatX Q V) (α : NatX P Q) (i : C) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : NatX P Q) : (id Q).comp α = α := rfl
@[simp] lemma comp_id (α : NatX P Q) : α.comp (id P) = α := rfl
lemma comp_assoc {U : C ⥤ Cx} (γ : NatX V U) (β : NatX Q V) (α : NatX P Q) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

instance : Zero (NatX P Q) := ⟨⟨0, by simp⟩⟩
instance : Add (NatX P Q) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by apply Cx.Hom.ext; intro i x; simp [naturality_apply]⟩⟩
instance : Neg (NatX P Q) :=
  ⟨fun α => ⟨-α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp [naturality_apply]⟩⟩
instance : Sub (NatX P Q) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by apply Cx.Hom.ext; intro i x; simp [naturality_apply]⟩⟩
instance : SMul ℕ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp [naturality_apply]⟩⟩
instance : SMul ℤ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by apply Cx.Hom.ext; intro i x; simp [naturality_apply]⟩⟩

instance : AddCommGroup (NatX P Q) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (i : C) : (0 : NatX P Q).app i = 0 := rfl
@[simp] lemma add_app (α β : NatX P Q) (i : C) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : NatX P Q) (i : C) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : NatX P Q) (i : C) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl

def whisker (α : NatX P Q) (F : D ⥤ C) : NatX (F ⋙ P) (F ⋙ Q) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

@[simp] lemma whisker_app (α : NatX P Q) (F : D ⥤ C) (i : D) :
    (α.whisker F).app i = α.app (F.obj i) := rfl

section
variable {Q : C ⥤ Cx.{u}}

def toNatTrans (α : NatX P Q) : P ⟶ Q where
  app := α.app
  naturality _ _ f := (α.naturality f).symm

def ofNatTrans (α : P ⟶ Q) : NatX P Q where
  app := α.app
  naturality f := (α.naturality f).symm

@[simp] lemma toNatTrans_app (α : NatX P Q) (i : C) :
    α.toNatTrans.app i = α.app i := rfl
@[simp] lemma ofNatTrans_app (α : P ⟶ Q) (i : C) : (ofNatTrans α).app i = α.app i := rfl
@[simp] lemma of_toNatTrans (α : NatX P Q) : ofNatTrans α.toNatTrans = α := rfl
@[simp] lemma to_ofNatTrans (α : P ⟶ Q) : (ofNatTrans α).toNatTrans = α := rfl

end

def Linear (α : NatX P Q) (R : Type*) [Ring R] [ScalarF R P] [ScalarF R Q] : Prop :=
  ∀ i, (α.app i).Linear R

def Semilinear (α : NatX P Q) (σ : R →+* S) [ScalarF R P] [ScalarF S Q] : Prop :=
  ∀ i, (α.app i).Semilinear σ

def Qiso (α : NatX P Q) : Prop := ∀ i, (α.app i).Qiso

end NatX

local instance fieldb572p4 : OAI.projectionType (@scalarInt) := @scalarInt

lemma Hom.linear_int (f : (Cx.Hom (X) (Y))) : f.Linear ℤ :=
  fun i => map_zsmul (f.f i)

abbrev ScalarF.int (P : C ⥤ Cx) : ScalarF ℤ P where
  linear _ := Hom.linear_int _

end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Pairing
section

/-!
# Pairings of complexes

`Pairing X Y Z` consists of bi-additive operations indexed by three
degrees, with Leibniz rule. Use `p.f h x y`, `p.leibniz h hi hj hk x y`
where h : i+j=k and hi : i+1 = i', etc.
The induced pairing `p.H h` on cohomology satisfies `p.H_cl`.
Naturality `p.Maps q a b c` and associativity `p.Assoc q r s`
descend to cohomology (`.H` methods).
`p.flip` is the Koszul transpose; graded commutativity means
`p.flip = p`. Also: pre/post-composition, bilinearity over scalars,
DGA laws, pairings of diagrams (`PairingF`).

`Cx.biAdd` makes a bi-additive map `A →+ B →+ C` from bi-additivity.
`Cx.sign : ℤ → ℤ` is (-1)^i; use `sign i • ...`.
-/

section
noncomputable section

open CategoryTheory
universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

/-- (-1)^i. -/
def sign (i : ℤ) : ℤ := i.negOnePow

variable {i j k : ℤ}

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := rfl
lemma sign_add (i j : ℤ) : sign (i+j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_add i j)
lemma sign_sub (i j : ℤ) : sign (i-j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_sub i j)
@[simp] lemma sign_neg (i : ℤ) : sign (-i) = sign i :=
  congrArg Units.val (Int.negOnePow_neg i)
@[simp] lemma sign_add_one (i : ℤ) : sign (i+1) = -sign i :=
  congrArg Units.val (Int.negOnePow_succ i)
@[simp] lemma sign_sub_one (i : ℤ) : sign (i-1) = -sign i := by simp [sign_sub]
lemma sign_natCast (n : ℕ) : sign n = (-1)^n := Int.coe_negOnePow_natCast n
lemma sign_eq_of_even (h : Even (i-j)) : sign i = sign j :=
  congrArg Units.val ((Int.negOnePow_eq_iff i j).mpr h)
@[simp] lemma sign_mul_self (i : ℤ) : sign i * sign i = 1 := by
  rw [← sign_sub, sub_self, sign_zero]

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

@[simp] lemma sign_smul_sign_smul (i : ℤ) (x : A) : sign i • sign i • x = x := by
  rw [← mul_smul, sign_mul_self, one_smul]

@[simp] lemma sign_smul_eq_zero (i : ℤ) (x : A) : sign i • x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← sign_smul_sign_smul i x, h, smul_zero], by rintro rfl; simp⟩

/-- Constructor from bi-additivity. -/
abbrev biAdd (f : A → B → C)
    (left : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (right : ∀ x y y', f x (y + y') = f x y + f x y') :
    A →+ B →+ C where
  toFun x := {
    toFun := f x
    map_add' := right x
    map_zero' := by simpa using (right x 0 0).symm }
  map_add' x x' := AddMonoidHom.ext (left x x')
  map_zero' := AddMonoidHom.ext fun y => show f 0 y = 0 by
    simpa using (left 0 0 y).symm

@[simp] lemma biAdd_apply (f : A → B → C) (left right) (x y) :
    biAdd f left right x y = f x y := rfl

end

/-- Bi-additive cup operation, with Koszul sign Leibniz rule. -/
structure Pairing (X : Cx.{u}) (Y : Cx.{v}) (Z : Cx.{w}) where
  f {i j k : ℤ} (h : i + j = k) : X.E i →+ Y.E j →+ Z.E k
  leibniz {i j k i' j' k' : ℤ} (h : i + j = k) (hi : i+1 = i') (hj : j+1 = j') (hk : k+1 = k')
    (x : X.E i) (y : Y.E j) :
    Z.d hk (f h x y) =
      f (by omega) (X.d hi x) y + sign i • f (by omega) x (Y.d hj y)

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}

namespace Pairing

lemma ext {p q : Pairing X Y Z}
    (h : ∀ i j k (e : i + j = k) x y, p.f e x y = q.f e x y) : p = q := by
  cases p; cases q; congr
  funext i j k e
  exact AddMonoidHom.ext fun x => AddMonoidHom.ext (h _ _ _ e x)

section
variable (p : Pairing X Y Z) (h : i + j = k)

@[simp] lemma cycle {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    Z.Cycle (p.f h x y) := by
  unfold Cycle; rw [p.leibniz h rfl rfl, hx.d_zero, hy.d_zero]; simp

lemma bdry_left {x : X.E i} {y : Y.E j} (hx : X.Bdry x) (hy : Y.Cycle y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨p.f (by omega) x y, ?_⟩
  rw [p.leibniz _ (sub_add_cancel _ _) rfl, hy.d_zero]
  simp

lemma bdry_right {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Bdry y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨y, rfl⟩ := hy
  refine ⟨sign i • p.f (by omega) x y, ?_⟩
  rw [map_zsmul, p.leibniz _ rfl (sub_add_cancel _ _), hx.d_zero]
  simp

-- First descend on the right, for left cycles.
open Classical in
def rightH (p : Pairing X Y Z) (h : i + j = k) (x : X.E i) : Y.H j →+ Z.H k :=
  if hx : X.Cycle x then
    Y.desc (fun y => Z.cl (p.f h x y))
      (by intro y y' hy hy'; simp [hx, hy, hy'])
      (by
        intro y hy
        have b := p.bdry_right h hx hy
        exact (cl_eq_zero b.cycle).mpr b)
  else 0

lemma rightH_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.rightH h x (Y.cl y) = Z.cl (p.f h x y) := by
  rw [rightH, dite_eq_left hx, desc_cl _ _ _ hy]

/-- Induced pairing in cohomology. -/
def H (p : Pairing X Y Z) (h : i + j = k) : X.H i →+ Y.H j →+ Z.H k :=
  X.desc (p.rightH h)
    (by
      intro x x' hx hx'
      apply H_ext
      intro y hy
      simp [rightH_cl, hx, hx', hy])
    (by
      intro x hx
      apply H_ext
      intro y hy
      have b := p.bdry_left h hx hy
      rw [rightH_cl _ _ hx.cycle hy]
      exact (cl_eq_zero b.cycle).mpr b)

@[simp] lemma H_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.H h (X.cl x) (Y.cl y) = Z.cl (p.f h x y) := by
  rw [H, desc_cl _ _ _ hx, rightH_cl _ _ hx hy]

/-- Koszul transpose. -/
def flip (p : Pairing X Y Z) : Pairing Y X Z where
  f {i j _} h := sign (i*j) • (p.f ((add_comm j i).trans h)).flip
  leibniz {i j k i' j' _} h hi hj hk y x := by
    subst i'; subst j'
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.flip_apply, map_zsmul]
    rw [p.leibniz _ rfl rfl, add_mul, one_mul, mul_add, mul_one,
      sign_add, sign_add, smul_add, add_comm]
    simp only [mul_smul]
    rw [smul_comm (sign i), sign_smul_sign_smul]

@[simp] lemma flip_f_apply (y : Y.E i) (x : X.E j) :
    p.flip.f h y x = sign (i*j) • p.f (by omega) x y := rfl

@[simp] lemma flip_flip : p.flip.flip = p := by
  apply Pairing.ext; intro i j k h x y
  simp [mul_comm i j]

@[simp] lemma flip_H_apply (y : Y.H i) (x : X.H j) :
    p.flip.H h y x = sign (i*j) • p.H (by omega) x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

/-- Naturality square. -/
def Maps (p : Pairing X Y Z) (q : Pairing X' Y' Z')
    (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (c : (Cx.Hom (Z) (Z'))) : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) x y,
    c.f k (p.f h x y) = q.f h (a.f i x) (b.f j y)

section
variable {p} {q : Pairing X' Y' Z'} {a : (Cx.Hom (X) (X'))} {b : (Cx.Hom (Y) (Y'))} {c : (Cx.Hom (Z) (Z'))}

lemma Maps.H (m : p.Maps q a b c) (x : X.H i) (y : Y.H j) :
    c.H k (p.H h x y) = q.H h (a.H i x) (b.H j y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [p.H_cl _ hx hy, c.H_cl (p.cycle h hx hy), m, a.H_cl hx, b.H_cl hy,
    q.H_cl _ (hx.map a) (hy.map b)]

lemma Maps.flip (m : p.Maps q a b c) : p.flip.Maps q.flip b a c := by
  intro i j k h y x
  rw [flip_f_apply, flip_f_apply, map_zsmul, m]

lemma Maps.comp {X'' : Cx} {Y'' : Cx} {Z'' : Cx} {r : Pairing X'' Y'' Z''}
    {a' : (Cx.Hom (X') (X''))} {b' : (Cx.Hom (Y') (Y''))} {c' : (Cx.Hom (Z') (Z''))}
    (n : q.Maps r a' b' c') (m : p.Maps q a b c) :
    p.Maps r (a'.comp a) (b'.comp b) (c'.comp c) := by
  intro i j k h x y
  simp only [Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [m, n]

end

def pre (p : Pairing X Y Z) (a : (Cx.Hom (X') (X))) (b : (Cx.Hom (Y') (Y))) : Pairing X' Y' Z where
  f h := biAdd (fun x y => p.f h (a.f _ x) (b.f _ y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [p.leibniz h hi hj, a.comm, b.comm]

@[simp] lemma pre_f_apply (a : (Cx.Hom (X') (X))) (b : (Cx.Hom (Y') (Y))) (x : X'.E i) (y : Y'.E j) :
    (p.pre a b).f h x y = p.f h (a.f i x) (b.f j y) := rfl

def post (p : Pairing X Y Z) (c : (Cx.Hom (Z) (Z'))) : Pairing X Y Z' where
  f h := biAdd (fun x y => c.f _ (p.f h x y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [c.comm, p.leibniz h hi hj, map_add, map_zsmul]

@[simp] lemma post_f_apply (c : (Cx.Hom (Z) (Z'))) (x : X.E i) (y : Y.E j) :
    (p.post c).f h x y = c.f k (p.f h x y) := rfl

@[simp] lemma pre_H_apply (a : (Cx.Hom (X') (X))) (b : (Cx.Hom (Y') (Y))) (x : X'.H i) (y : Y'.H j) :
    (p.pre a b).H h x y = p.H h (a.H i x) (b.H j y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

@[simp] lemma post_H_apply (c : (Cx.Hom (Z) (Z'))) (x : X.H i) (y : Y.H j) :
    (p.post c).H h x y = c.H k (p.H h x y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

lemma maps_iff (q : Pairing X' Y' Z') (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (c : (Cx.Hom (Z) (Z'))) :
    p.Maps q a b c ↔ p.post c = q.pre a b := by
  constructor
  · intro m; apply Pairing.ext; intro i j k h x y; exact m h x y
  · intro m i j k h x y
    exact congrArg (fun r => r.f h x y) m

end

/-- Generalized associativity (arguments ordered left-inner, left-outer,
right-inner, right-outer). -/
def Assoc (p : Pairing X Y Z) (q : Pairing Z X' Z') (r : Pairing Y X' Y')
    (s : Pairing X Y' Z') : Prop :=
  ∀ ⦃i j k ij jk n : ℤ⦄ (h : i+j=ij) (g : j+k=jk) (t : ij+k=n) x y z,
    q.f t (p.f h x y) z = s.f (by omega) x (r.f g y z)

lemma Assoc.H {p : Pairing X Y Z} {q : Pairing Z X' Z'} {r : Pairing Y X' Y'}
    {s : Pairing X Y' Z'} (m : p.Assoc q r s)
    {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (t : ij+k=n)
    (x : X.H i) (y : Y.H j) (z : X'.H k) :
    q.H t (p.H h x y) z = s.H (by omega) x (r.H g y z) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  obtain ⟨z, hz, rfl⟩ := cl_surj z
  rw [p.H_cl h hx hy, r.H_cl g hy hz, q.H_cl _ (p.cycle h hx hy) hz,
    s.H_cl _ hx (r.cycle g hy hz), m h g t]

def LeftLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [X.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h (r • x) y = r • p.f h x y

def RightLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [Y.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h x (r • y) = r • p.f h x y

structure Bilinear (p : Pairing X Y Z) (R : Type*)
    [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R] : Prop where
  left : p.LeftLinear R
  right : p.RightLinear R

section
variable {R : Type*} [Ring R] [Z.Scalar R] {p : Pairing X Y Z}

lemma LeftLinear.H [X.Scalar R] (hp : p.LeftLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h (r • x) y = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hx, H_cl _ _ (hx.smul r) hy, H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

lemma RightLinear.H [Y.Scalar R] (hp : p.RightLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h x (r • y) = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hy, H_cl _ _ hx (hy.smul r), H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

lemma LeftLinear.flip [X.Scalar R] (hp : p.LeftLinear R) : p.flip.RightLinear R := by
  intro i j k h r x y
  rw [flip_f_apply, flip_f_apply, hp, smul_comm]

lemma RightLinear.flip [Y.Scalar R] (hp : p.RightLinear R) : p.flip.LeftLinear R := by
  intro i j k h r x y
  rw [flip_f_apply, flip_f_apply, hp, smul_comm]

lemma Bilinear.flip [X.Scalar R] [Y.Scalar R] (hp : p.Bilinear R) : p.flip.Bilinear R :=
  ⟨hp.right.flip, hp.left.flip⟩

lemma Bilinear.pre [X.Scalar R] [Y.Scalar R] [X'.Scalar R] [Y'.Scalar R]
    (hp : p.Bilinear R) {a : (Cx.Hom (X') (X))} {b : (Cx.Hom (Y') (Y))} (ha : a.Linear R) (hb : b.Linear R) :
    (p.pre a b).Bilinear R := by
  constructor <;> intro i j k h r x y <;> rw [pre_f_apply, pre_f_apply]
  · rw [ha, hp.left]
  · rw [hb, hp.right]

lemma Bilinear.post [X.Scalar R] [Y.Scalar R] [Z'.Scalar R]
    (hp : p.Bilinear R) {c : (Cx.Hom (Z) (Z'))} (hc : c.Linear R) :
    (p.post c).Bilinear R := by
  constructor <;> intro i j k h r x y <;> rw [post_f_apply, post_f_apply]
  · rw [hp.left, hc]
  · rw [hp.right, hc]

end

section
local instance fieldb573p0 : OAI.projectionType (@scalarInt) := @scalarInt
lemma bilinear_int (p : Pairing X Y Z) : p.Bilinear ℤ := by
  constructor <;> intro i j k h r x y <;> simp
end

section
variable {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

def fLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.E i →ₗ[R] Y.E j →ₗ[R] Z.E k :=
  LinearMap.mk₂ R (fun x y => p.f h x y) (by simp) (hp.left h) (by simp) (hp.right h)

def HLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.H i →ₗ[R] Y.H j →ₗ[R] Z.H k :=
  LinearMap.mk₂ R (fun x y => p.H h x y) (by simp) (hp.left.H h) (by simp) (hp.right.H h)

@[simp] lemma fLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.E i) (y : Y.E j) : p.fLinear hp h x y = p.f h x y := rfl

@[simp] lemma HLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.H i) (y : Y.H j) : p.HLinear hp h x y = p.H h x y := rfl

end

/-- DGA axioms (associative and unital). -/
structure DGA (p : Pairing X X X) (e : X.E 0) : Prop where
  assoc : p.Assoc p p p
  cycle_one : X.Cycle e
  one_mul {i : ℤ} (x : X.E i) : p.f (zero_add i) e x = x
  mul_one {i : ℤ} (x : X.E i) : p.f (add_zero i) x e = x

lemma DGA.H_one_mul {p : Pairing X X X} {e : X.E 0} (h : p.DGA e) (x : X.H i) :
    p.H (zero_add i) (X.cl e) x = x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [p.H_cl _ h.cycle_one hx, h.one_mul]

lemma DGA.H_mul_one {p : Pairing X X X} {e : X.E 0} (h : p.DGA e) (x : X.H i) :
    p.H (add_zero i) x (X.cl e) = x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [p.H_cl _ hx h.cycle_one, h.mul_one]

end Pairing

variable {C D : Type*} [Category* C] [Category* D]

/-- Natural pairing of diagrams. -/
structure PairingF (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) (V : C ⥤ Cx.{w}) where
  app (i : C) : Pairing (P.obj i) (Q.obj i) (V.obj i)
  naturality {i j : C} (f : i ⟶ j) :
    (app i).Maps (app j) (P.map f) (Q.map f) (V.map f)

lemma PairingF.ext {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}} {u v : PairingF P Q V} (h0 : @u.app = @v.app) : u = v := by
  cases u; cases v; cases h0; rfl

namespace PairingF

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}
  {P' : C ⥤ Cx.{u'}} {Q' : C ⥤ Cx.{v'}} {V' : C ⥤ Cx.{w'}}

def flip (p : PairingF P Q V) : PairingF Q P V where
  app i := (p.app i).flip
  naturality f := (p.naturality f).flip

@[simp] lemma flip_app (p : PairingF P Q V) (i : C) : p.flip.app i = (p.app i).flip := rfl
@[simp] lemma flip_flip (p : PairingF P Q V) : p.flip.flip = p := by apply PairingF.ext; funext; simp

def pre (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) : PairingF P' Q' V where
  app i := (p.app i).pre (a.app i) (b.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, p.naturality,
      a.naturality_apply, b.naturality_apply]

@[simp] lemma pre_app (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) (i : C) :
    (p.pre a b).app i = (p.app i).pre (a.app i) (b.app i) := rfl

def post (p : PairingF P Q V) (c : NatX V V') : PairingF P Q V' where
  app i := (p.app i).post (c.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, c.naturality_apply, p.naturality]

@[simp] lemma post_app (p : PairingF P Q V) (c : NatX V V') (i : C) :
    (p.post c).app i = (p.app i).post (c.app i) := rfl

def whisker (p : PairingF P Q V) (F : D ⥤ C) : PairingF (F ⋙ P) (F ⋙ Q) (F ⋙ V) where
  app i := p.app (F.obj i)
  naturality f := p.naturality (F.map f)

@[simp] lemma whisker_app (p : PairingF P Q V) (F : D ⥤ C) (i : D) :
    (p.whisker F).app i = p.app (F.obj i) := rfl

def Bilinear (p : PairingF P Q V) (R : Type*) [Ring R]
    [ScalarF R P] [ScalarF R Q] [ScalarF R V] : Prop :=
  ∀ i, (p.app i).Bilinear R

def Maps (p : PairingF P Q V) (q : PairingF P' Q' V')
    (a : NatX P P') (b : NatX Q Q') (c : NatX V V') : Prop :=
  ∀ i, (p.app i).Maps (q.app i) (a.app i) (b.app i) (c.app i)

end PairingF
end OAI.NumberTheory.Transcendence.Cx

end
end
end
