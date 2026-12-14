import Mathlib.LinearAlgebra.Quotient.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part020Cart
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex
section

/-!
# Subcomplexes

A `Subcomplex` A of X coerces to a family of additive subgroups.
Use `A.cx`, `A.quot`, `A.ι`, `A.π`, `A.shortExact`. Term accessors:
`A.val`, `A.sub` (constructor), and `A.π.f`. For scalar action on X,
`[A.Stable R]` activates scalar on subcomplex and quotient.

`A.lift`, `A.desc`, `f.restrict`, `f.mapQuot`; condition
`f.MapsTo A B` unfolds to ∀ ⦃i⦄ ⦃x⦄, ... .
Images/inverse images: `A.map f`, `B.comap f`; `f.ker`, `f.range`.
`p.restrict` restricts a pairing.
-/

section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Cx

/-- The usual quotient `G ⧸ N` of abelian groups, via a synonym so
we can choose a group structure with tight ℤ-scalar coherence for
complexes over varying rings. (The natural quotient of rings of scalars
is *not* being taken; these are module quotients.) The group structure
is defeq to that of `G ⧸ N` at default transparency. -/
def QuotAb (G : Type*) [AddCommGroup G] (N : AddSubgroup G) : Type _ :=
  G ⧸ N

namespace QuotAb

variable {G : Type*} [AddCommGroup G] {N : AddSubgroup G}

def act (f : G →+ G) (h : ∀ x ∈ N, f x ∈ N) : QuotAb G N → QuotAb G N :=
  QuotientAddGroup.map _ _ f (fun x => h x)

def actScalar {S : Type*} [Ring S] [Module S G]
    (h : ∀ r : S, ∀ x ∈ N, r • x ∈ N) (r : S) : QuotAb G N → QuotAb G N :=
  act { toFun := fun x => r • x
        map_add' := smul_add r
        map_zero' := smul_zero r } (h r)

instance : AddCommGroup (QuotAb G N) :=
  @HCore.reset _ (inferInstance : AddCommGroup (G ⧸ N))
    (actScalar (fun n _ hx => N.zsmul_mem hx n)) (fun _ _ => rfl)

def mk (N : AddSubgroup G) : G →+ QuotAb G N :=
  QuotientAddGroup.mk' N

lemma surj : Surjective (mk N) := QuotientAddGroup.mk'_surjective _

lemma mk_eq_zero (x : G) : mk N x = 0 ↔ x ∈ N := QuotientAddGroup.eq_zero_iff _

def module (R : Type*) [Ring R] [Module R G]
    (h : ∀ r : R, ∀ x ∈ N, r • x ∈ N) : Module R (QuotAb G N) :=
  letI : SMul R (QuotAb G N) := ⟨actScalar h⟩
  surj.module R (mk N) (fun _ _ => rfl)

variable {G' : Type*} [AddCommGroup G'] {N' : AddSubgroup G'}

def map (f : G →+ G') (h : ∀ x ∈ N, f x ∈ N') : QuotAb G N →+ QuotAb G' N' :=
  QuotientAddGroup.map _ _ f (fun x => h x)

def lift (f : G →+ G') (h : ∀ x ∈ N, f x = 0) : QuotAb G N →+ G' :=
  QuotientAddGroup.lift _ f (fun x => h x)

@[simp] lemma map_mk (f : G →+ G') (h) (x : G) : map f h (mk N x) = mk N' (f x) := rfl
@[simp] lemma lift_mk (f : G →+ G') (h) (x : G) : lift f h (mk N x) = f x := rfl

end QuotAb

structure Subcomplex (X : Cx) where
  obj (i : ℤ) : AddSubgroup (X.E i)
  d_mem {i j : ℤ} (h : i+1=j) {x : X.E i} : x ∈ obj i → X.d h x ∈ obj j

variable {X : Cx} {Y : Cx} {Z : Cx}
  (A : X.Subcomplex) (B : Y.Subcomplex)
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

namespace Subcomplex

instance : CoeFun (X.Subcomplex) (fun _ => ∀ i, AddSubgroup (X.E i)) := ⟨obj⟩

lemma obj_injective : Injective (obj : X.Subcomplex → _) := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {A A' : X.Subcomplex} (h : ∀ i x, x ∈ A i ↔ x ∈ A' i) : A = A' :=
  obj_injective (funext fun i => SetLike.ext (h i))

instance : LE (X.Subcomplex) := ⟨fun A B => A.obj ≤ B.obj⟩
instance : LT (X.Subcomplex) := ⟨fun A B => A.obj < B.obj⟩
instance : Top (X.Subcomplex) := ⟨⟨fun _ => ⊤, by simp⟩⟩
instance : Bot (X.Subcomplex) := ⟨⟨fun _ => ⊥, by simp⟩⟩
instance : Min (X.Subcomplex) :=
  ⟨fun A B => ⟨fun i => A i ⊓ B i, fun h _ hx => ⟨A.d_mem h hx.1, B.d_mem h hx.2⟩⟩⟩
instance : Max (X.Subcomplex) :=
  ⟨fun A B => ⟨fun i => A i ⊔ B i, by
    intro i j h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.d_mem h hx,_,B.d_mem h hy,(map_add _ _ _).symm⟩⟩⟩
instance : InfSet (X.Subcomplex) :=
  ⟨fun s => ⟨fun i => ⨅ A ∈ s, A i, by
    intro i j h x
    simp only [AddSubgroup.mem_iInf]
    exact fun hx A m => A.d_mem h (hx A m)⟩⟩
instance : SupSet (X.Subcomplex) :=
  ⟨fun s => ⟨fun i => ⨆ A ∈ s, A i, by
    intro i j h
    have adj : (⨆ A ∈ s, A i) ≤ (⨆ A ∈ s, A j).comap (X.d h) :=
      iSup₂_le fun A m _ hx => by
        rw [AddSubgroup.mem_comap]
        exact (le_iSup₂ (f := fun A (_ : A ∈ s) => A j) A m) (A.d_mem h hx)
    exact fun _ hx => adj hx⟩⟩

@[simp] lemma top_obj (i : ℤ) : (⊤ : X.Subcomplex) i = ⊤ := rfl
@[simp] lemma bot_obj (i : ℤ) : (⊥ : X.Subcomplex) i = ⊥ := rfl
@[simp] lemma inf_obj (A' : X.Subcomplex) (i : ℤ) : (A ⊓ A') i = A i ⊓ A' i := rfl
@[simp] lemma sup_obj (A' : X.Subcomplex) (i : ℤ) : (A ⊔ A') i = A i ⊔ A' i := rfl
lemma sInf_obj (s : Set (X.Subcomplex)) (i : ℤ) : sInf s i = ⨅ A ∈ s, A i := rfl
lemma sSup_obj (s : Set (X.Subcomplex)) (i : ℤ) : sSup s i = ⨆ A ∈ s, A i := rfl

instance : CompleteLattice (X.Subcomplex) :=
  obj_injective.completeLattice obj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro; funext; simp [sSup_obj])
    (by intro; funext; simp [sInf_obj]) rfl rfl

@[simp] lemma iInf_obj {ι : Sort*} (A : ι → X.Subcomplex) (i : ℤ) :
    (⨅ j, A j) i = ⨅ j, A j i := by
  rw [iInf, sInf_obj, iInf_range]

@[simp] lemma iSup_obj {ι : Sort*} (A : ι → X.Subcomplex) (i : ℤ) :
    (⨆ j, A j) i = ⨆ j, A j i := by
  rw [iSup, sSup_obj, iSup_range]

lemma le_def (A' : X.Subcomplex) : A ≤ A' ↔ ∀ i, A i ≤ A' i := Iff.rfl

@[simp] lemma reindex_mem (h : i=j) (x : X.E i) :
    X.reindex h x ∈ A j ↔ x ∈ A i := by subst j; rfl

/-! ## Subcomplex -/

def cx : Cx where
  E i := .of (A i)
  d h := ((X.d h).comp (A _).subtype).codRestrict _ (fun x => A.d_mem h x.2)
  d_d _ _ _ := Subtype.ext (d_d ..)

def val : A.cx.E i →+ X.E i := (A i).subtype

@[simp] lemma val_mem (x : A.cx.E i) : A.val x ∈ A i := x.2

lemma val_ext {x y : A.cx.E i} (h : A.val x = A.val y) : x = y := Subtype.ext h
lemma val_ext_iff {x y : A.cx.E i} : x = y ↔ A.val x = A.val y := ⟨congrArg A.val, A.val_ext⟩
lemma val_injective : Injective (A.val (i := i)) := fun _ _ => A.val_ext

def sub (x : X.E i) (hx : x ∈ A i) : A.cx.E i := ⟨x,hx⟩

@[simp] lemma val_sub (x : X.E i) (hx : x ∈ A i) : A.val (A.sub x hx) = x := rfl
@[simp] lemma sub_val (x : A.cx.E i) : A.sub (A.val x) (A.val_mem x) = x := rfl

@[simp] lemma val_d (h : i+1=j) (x : A.cx.E i) :
    A.val (A.cx.d h x) = X.d h (A.val x) := rfl

@[simp] lemma val_reindex (h : i=j) (x : A.cx.E i) :
    A.val (A.cx.reindex h x) = X.reindex h (A.val x) := by subst j; rfl

lemma cycle_iff (x : A.cx.E i) : A.cx.Cycle x ↔ X.Cycle (A.val x) :=
  A.val_injective.eq_iff.symm

def ι : (OAI.NumberTheory.Transcendence.Cx.Hom (A.cx) (X)) where
  f _ := A.val
  comm _ _ := rfl

@[simp] lemma ι_f : A.ι.f i = A.val := rfl

lemma mem_iff (x : X.E i) : x ∈ A i ↔ ∃ a, A.val a = x :=
  ⟨fun h => ⟨A.sub x h,rfl⟩, by rintro ⟨_,rfl⟩; exact A.val_mem _⟩

@[simp] lemma cycle_val (x : A.cx.E i) : X.Cycle (A.val x) ↔ A.cx.Cycle x :=
  (A.cycle_iff x).symm

@[simp] lemma cycle_sub (x : X.E i) (hx : x ∈ A i) :
    A.cx.Cycle (A.sub x hx) ↔ X.Cycle x := A.cycle_iff _

def lift (f : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (X))) (h : ∀ i x, f.f i x ∈ A i) : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (A.cx)) where
  f i := (f.f i).codRestrict _ (h i)
  comm _ _ := A.val_ext (f.comm ..)

@[simp] lemma val_lift (f : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (X))) (h) (y : Y.E i) :
    A.val ((A.lift f h).f i y) = f.f i y := rfl

@[simp] lemma ι_lift (f : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (X))) (h) : A.ι.comp (A.lift f h) = f := rfl

lemma ι_cancel {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (A.cx))} (h : A.ι.comp f = A.ι.comp g) : f = g :=
  Hom.ext fun i x => A.val_ext (congrArg (fun v => v.f i x) h)

/-! ## Quotient -/

def quot : Cx where
  E i := .of (QuotAb (X.E i) (A i))
  d h := QuotAb.map (X.d h) (fun _ hx => A.d_mem h hx)
  d_d {i j k} h g x := by
    obtain ⟨x,rfl⟩ := QuotAb.surj x
    exact congrArg (QuotAb.mk (A k)) (X.d_d h g x)

def π : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (A.quot)) where
  f i := QuotAb.mk (A i)
  comm _ _ := rfl

lemma π_surjective : Surjective (A.π.f i) := QuotAb.surj

@[simp] lemma π_eq_zero (x : X.E i) : A.π.f i x = 0 ↔ x ∈ A i :=
  QuotAb.mk_eq_zero _

lemma π_eq (x y : X.E i) : A.π.f i x = A.π.f i y ↔ x - y ∈ A i := by
  rw [← sub_eq_zero, ← map_sub, A.π_eq_zero]

@[simp] lemma π_val (x : A.cx.E i) : A.π.f i (A.val x) = 0 := (A.π_eq_zero _).mpr (A.val_mem x)

lemma shortExact : ShortExact A.ι A.π where
  inj _ := A.val_injective
  exact _ x := (A.π_eq_zero x).trans (A.mem_iff x)
  surj _ := A.π_surjective

@[simp] lemma π_ι : A.π.comp A.ι = 0 := A.shortExact.comp_eq_zero

def desc (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : ∀ i, ∀ x ∈ A i, f.f i x = 0) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.quot) (Y)) where
  f i := QuotAb.lift (f.f i) (h i)
  comm _ z := by
    obtain ⟨x,rfl⟩ := A.π_surjective z
    exact f.comm _ x

@[simp] lemma desc_π (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h) : (A.desc f h).comp A.π = f := rfl
@[simp] lemma desc_π_apply (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h) (x : X.E i) :
    (A.desc f h).f i (A.π.f i x) = f.f i x := rfl

lemma π_cancel {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (A.quot) (Y))} (h : f.comp A.π = g.comp A.π) : f = g := by
  apply Cx.Hom.ext; intro i x
  obtain ⟨x,rfl⟩ := A.π_surjective x
  exact congrArg (fun v => v.f i x) h

instance [Subsingleton (X.E i)] : Subsingleton (A.cx.E i) := A.val_injective.subsingleton
instance [Subsingleton (X.E i)] : Subsingleton (A.quot.E i) := A.π_surjective.subsingleton

lemma cx_zero_iff : Subsingleton (A.cx.E i) ↔ A i = ⊥ := by
  change Subsingleton (A i) ↔ _
  constructor
  · intro _
    exact le_bot_iff.mp (fun x hx => congrArg Subtype.val
      (Subsingleton.elim (⟨x,hx⟩ : A i) 0))
  · intro h
    rw [h]
    infer_instance

lemma quot_zero_iff : Subsingleton (A.quot.E i) ↔ A i = ⊤ := by
  constructor
  · intro _
    exact top_unique (fun x _ => (A.π_eq_zero x).mp (Subsingleton.elim ..))
  · intro h
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := A.π_surjective x
    obtain ⟨y,rfl⟩ := A.π_surjective y
    simp [A.π_eq,h]

/-! ## Scalars -/

class Stable (A : X.Subcomplex) (R : Type*) [Ring R] [X.Scalar R] : Prop where
  smul_mem {i : ℤ} (r : R) {x : X.E i} : x ∈ A i → r • x ∈ A i

section
variable [X.Scalar R] [A.Stable R]

lemma smul_mem (r : R) {x : X.E i} (hx : x ∈ A i) : r • x ∈ A i := Stable.smul_mem r hx

variable (R) in
def submodule (i : ℤ) : Submodule R (X.E i) where
  __ := A i
  smul_mem' := A.smul_mem

@[simp] lemma mem_submodule (x : X.E i) : x ∈ A.submodule R i ↔ x ∈ A i := Iff.rfl

instance : A.cx.Scalar R where
  inst i := inferInstanceAs (Module R (A.submodule R i))
  d_smul _ _ _ := A.val_ext (d_smul ..)

instance : A.quot.Scalar R where
  inst i := QuotAb.module R (fun r _ hx => A.smul_mem r hx)
  d_smul h r x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (d_smul h r x)

@[simp] lemma val_smul (r : R) (x : A.cx.E i) : A.val (r • x) = r • A.val x := rfl
@[simp] lemma π_smul (r : R) (x : X.E i) : A.π.f i (r • x) = r • A.π.f i x := rfl

@[simp] lemma linear_ι : A.ι.Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π : A.π.Linear R := fun _ _ _ => rfl

lemma semilinear_lift [Y.Scalar S] {σ : S →+* R} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (X))} (hf : f.Semilinear σ) (h) :
    (A.lift f h).Semilinear σ := fun _ _ _ => A.val_ext (hf ..)

lemma semilinear_desc [Y.Scalar S] {σ : R →+* S} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} (hf : f.Semilinear σ) (h) :
    (A.desc f h).Semilinear σ := by
  intro i r x
  obtain ⟨x,rfl⟩ := A.π_surjective x
  exact hf i r x

lemma linear_lift [Y.Scalar R] {f : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (X))} (hf : f.Linear R) (h) :
    (A.lift f h).Linear R := A.semilinear_lift hf.semi h

lemma linear_desc [Y.Scalar R] {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} (hf : f.Linear R) (h) :
    (A.desc f h).Linear R := A.semilinear_desc hf.semi h

variable [X.Scalar S] [A.Stable S]

instance [SMul R S] [IsScalarTower R S (X.E i)] : IsScalarTower R S (A.cx.E i) :=
  ⟨fun _ _ _ => A.val_ext (smul_assoc ..)⟩

instance [SMul R S] [IsScalarTower R S (X.E i)] : IsScalarTower R S (A.quot.E i) where
  smul_assoc r s x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (smul_assoc r s x)

instance [SMulCommClass R S (X.E i)] : SMulCommClass R S (A.cx.E i) :=
  ⟨fun _ _ _ => A.val_ext (smul_comm ..)⟩

instance [SMulCommClass R S (X.E i)] : SMulCommClass R S (A.quot.E i) where
  smul_comm r s x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (smul_comm r s x)

end

instance (priority := low) stable_int [inst : X.Scalar ℤ] : A.Stable ℤ := by
  rw [show inst = X.scalarInt from Subsingleton.elim ..]
  clear inst
  let := X.scalarInt
  exact ⟨fun n _ hx => (A _).zsmul_mem hx n⟩

section
local instance fieldbpi233p0 : OAI.piProjectionType (@scalarInt) := @scalarInt

end

section
variable [X.Scalar R]

instance : (⊤ : X.Subcomplex).Stable R := ⟨by simp⟩
instance : (⊥ : X.Subcomplex).Stable R := ⟨by simp⟩

instance (A' : X.Subcomplex) [A.Stable R] [A'.Stable R] : (A ⊓ A').Stable R :=
  ⟨fun r _ hx => ⟨A.smul_mem r hx.1, A'.smul_mem r hx.2⟩⟩

instance (A' : X.Subcomplex) [A.Stable R] [A'.Stable R] : (A ⊔ A').Stable R where
  smul_mem r := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.smul_mem r hx,_,A'.smul_mem r hy,(smul_add ..).symm⟩

instance {ι : Sort*} (A : ι → X.Subcomplex) [∀ j, (A j).Stable R] :
    (⨅ j, A j).Stable R where
  smul_mem r := by
    simp only [iInf_obj, AddSubgroup.mem_iInf]
    exact fun hx j => (A j).smul_mem r (hx j)

instance {ι : Sort*} (A : ι → X.Subcomplex) [∀ j, (A j).Stable R] :
    (⨆ j, A j).Stable R where
  smul_mem {i} r := by
    rw [iSup_obj]
    have h : (⨆ j, A j i) ≤ (⨆ j, A j i).comap ((X.smulMap r).f i) :=
      iSup_le fun j _ hx => by
        rw [AddSubgroup.mem_comap]
        exact (le_iSup (fun j => A j i) j) ((A j).smul_mem r hx)
    exact fun _ hx => h hx

end

/-! ## Images and preimages -/

def map (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : Y.Subcomplex where
  obj i := (A i).map (f.f i)
  d_mem h := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, A.d_mem h hx, (f.comm h x).symm⟩

def comap (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : X.Subcomplex where
  obj i := (B i).comap (f.f i)
  d_mem h := by
    intro x hx; rw [AddSubgroup.mem_comap, ← f.comm]
    exact B.d_mem h hx

@[simp] lemma mem_map (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (y : Y.E i) :
    y ∈ A.map f i ↔ ∃ x ∈ A i, f.f i x = y := Iff.rfl

@[simp] lemma mem_comap (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (x : X.E i) :
    x ∈ B.comap f i ↔ f.f i x ∈ B i := Iff.rfl

lemma map_le_iff_le_comap (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : A.map f ≤ B ↔ A ≤ B.comap f :=
  forall_congr' fun _ => AddSubgroup.map_le_iff_le_comap

lemma stable_map [X.Scalar R] [Y.Scalar R] [A.Stable R] {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))}
    (hf : f.Linear R) : (A.map f).Stable R where
  smul_mem r := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, A.smul_mem r hx, hf _ r x⟩

lemma stable_comap [X.Scalar R] [Y.Scalar S] [B.Stable S]
    {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} {σ : R →+* S} (hf : f.Semilinear σ) : (B.comap f).Stable R where
  smul_mem r := by
    intro x hx; rw [mem_comap, hf]; exact B.smul_mem _ hx

instance [X.Scalar R] [Y.Scalar R] [A.Stable R] (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) [hf : Fact (f.Linear R)] :
    (A.map f).Stable R := A.stable_map hf.out
instance [X.Scalar R] [Y.Scalar R] [B.Stable R] (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) [hf : Fact (f.Linear R)] :
    (B.comap f).Stable R := B.stable_comap hf.out.semi

end Subcomplex

/-! ## Kernel, range -/

namespace Hom

def ker (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : X.Subcomplex := (⊥ : Y.Subcomplex).comap f

@[simp] lemma mem_ker (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (x : X.E i) :
    x ∈ f.ker i ↔ f.f i x = 0 := Iff.rfl

def range (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : Y.Subcomplex where
  obj i := (f.f i).range
  d_mem h := by rintro _ ⟨x,rfl⟩; exact ⟨_, (f.comm h x).symm⟩

@[simp] lemma mem_range (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (y : Y.E i) :
    y ∈ f.range i ↔ ∃ x, f.f i x = y := Iff.rfl

lemma range_eq (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : f.range = (⊤ : X.Subcomplex).map f := by apply Subcomplex.ext; intro i x; simp

lemma ker_eq_bot (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : f.ker = ⊥ ↔ ∀ i, Injective (f.f i) := by
  rw [← le_bot_iff, Subcomplex.le_def]
  exact forall_congr' fun i => (injective_iff_map_eq_zero (f.f i)).symm

lemma range_eq_top (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : f.range = ⊤ ↔ ∀ i, Surjective (f.f i) := by
  rw [← top_le_iff]
  exact ⟨fun h i _ => h i trivial, fun h i _ _ => h i _⟩

lemma Semilinear.stable_ker [X.Scalar R] [Y.Scalar S]
    {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} {σ : R →+* S} (hf : f.Semilinear σ) : f.ker.Stable R :=
  Subcomplex.stable_comap _ hf

instance [X.Scalar R] [Y.Scalar R] (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) [hf : Fact (f.Linear R)] :
    f.ker.Stable R := hf.out.semi.stable_ker

instance [X.Scalar R] [Y.Scalar R] (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) [Fact (f.Linear R)] :
    f.range.Stable R := by rw [range_eq]; infer_instance

variable (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)))

@[simp] lemma f_val_ker (x : f.ker.cx.E i) : f.f i (f.ker.val x) = 0 := x.2

@[simp] lemma comp_ker : f.comp f.ker.ι = 0 := by apply Cx.Hom.ext; intro i x; simp

lemma exact_ker (i : ℤ) : Exact (f.ker.ι.f i) (f.f i) := fun x => f.ker.mem_iff x

lemma exact_range (i : ℤ) : Exact (f.f i) (f.range.π.f i) := fun y => f.range.π_eq_zero y

lemma shortExact_ker (hf : ∀ i, Surjective (f.f i)) : ShortExact f.ker.ι f :=
  ⟨fun _ => f.ker.val_injective, f.exact_ker, hf⟩

lemma shortExact_range (hf : ∀ i, Injective (f.f i)) : ShortExact f f.range.π :=
  ⟨hf, f.exact_range, fun _ => f.range.π_surjective⟩

def toFiber : (OAI.NumberTheory.Transcendence.Cx.Hom (f.ker.cx) (fiber f)) :=
  fiber.lift f.ker.ι (Homotopy.ofEq f.comp_ker)

@[simp] lemma toFiber_f_apply (x : f.ker.cx.E i) :
    f.toFiber.f i x = fiber.mk (f.ker.val x) 0 := rfl

lemma qiso_toFiber (hf : ∀ i, Surjective (f.f i)) : f.toFiber.Qiso :=
  (f.shortExact_ker hf).qiso_toFiber

@[simp] lemma linear_toFiber [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] :
    f.toFiber.Linear R := by intro i r x; apply Cx.fiber.ext <;> simp

/-! ## Restriction and descent -/

def MapsTo (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∀ ⦃i⦄ ⦃x⦄, x ∈ A i → f.f i x ∈ B i

lemma mapsTo_iff_le_comap : f.MapsTo A B ↔ A ≤ B.comap f := Iff.rfl
lemma mapsTo_iff_map_le : f.MapsTo A B ↔ A.map f ≤ B :=
  (A.map_le_iff_le_comap B f).symm

variable {A B}

def restrict (m : f.MapsTo A B) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.cx) (B.cx)) :=
  B.lift (f.comp A.ι) (fun _ x => m (A.val_mem x))

def mapQuot (m : f.MapsTo A B) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.quot) (B.quot)) :=
  A.desc (B.π.comp f) (fun _ _ hx => (B.π_eq_zero _).mpr (m hx))

@[simp] lemma val_restrict (m : f.MapsTo A B) (x : A.cx.E i) :
    B.val ((f.restrict m).f i x) = f.f i (A.val x) := rfl

@[simp] lemma mapQuot_π_apply (m : f.MapsTo A B) (x : X.E i) :
    (f.mapQuot m).f i (A.π.f i x) = B.π.f i (f.f i x) := rfl

@[simp] lemma ι_restrict (m : f.MapsTo A B) :
    B.ι.comp (f.restrict m) = f.comp A.ι := rfl

@[simp] lemma mapQuot_π (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π = B.π.comp f := rfl

variable {f}

lemma MapsTo.comp {C : Z.Subcomplex} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))} (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.comp f).MapsTo A C := fun _ _ hx => n (m hx)

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

lemma restrict_comp {C : Z.Subcomplex} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))} (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.restrict n).comp (f.restrict m) = (g.comp f).restrict (n.comp m) := rfl

lemma mapQuot_comp {C : Z.Subcomplex} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))} (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.mapQuot n).comp (f.mapQuot m) = (g.comp f).mapQuot (n.comp m) :=
  A.π_cancel (by rw [comp_assoc, mapQuot_π, mapQuot_π, ← comp_assoc, mapQuot_π, comp_assoc])

@[simp] lemma restrict_id :
    (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

@[simp] lemma mapQuot_id :
    (id X).mapQuot (mapsTo_id.mpr (le_refl A)) = id _ :=
  A.π_cancel (by simp)

variable [X.Scalar R] [A.Stable R]

section
variable [Y.Scalar S] [B.Stable S] {σ : R →+* S}

lemma Semilinear.restrict (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.restrict m).Semilinear σ :=
  fun _ _ _ => B.val_ext (hf ..)

lemma Semilinear.mapQuot (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.mapQuot m).Semilinear σ := by
  intro i r x
  obtain ⟨x,rfl⟩ := A.π_surjective x
  rw [← A.π_smul, mapQuot_π_apply, mapQuot_π_apply, hf, B.π_smul]

end

variable [Y.Scalar R] [B.Stable R]

lemma Linear.restrict (hf : f.Linear R) (m : f.MapsTo A B) :
    (f.restrict m).Linear R := hf.semi.restrict m

lemma Linear.mapQuot (hf : f.Linear R) (m : f.MapsTo A B) :
    (f.mapQuot m).Linear R := hf.semi.mapQuot m

end Hom

namespace Subcomplex

variable {A} {A' A'' : X.Subcomplex}

def inclusion (h : A ≤ A') : (OAI.NumberTheory.Transcendence.Cx.Hom (A.cx) (A'.cx)) :=
  (Hom.id _).restrict (Hom.mapsTo_id.mpr h)

def projection (h : A ≤ A') : (OAI.NumberTheory.Transcendence.Cx.Hom (A.quot) (A'.quot)) :=
  (Hom.id _).mapQuot (Hom.mapsTo_id.mpr h)

@[simp] lemma val_inclusion (h : A ≤ A') (x : A.cx.E i) :
    A'.val ((inclusion h).f i x) = A.val x := rfl

@[simp] lemma ι_inclusion (h : A ≤ A') : A'.ι.comp (inclusion h) = A.ι := rfl

@[simp] lemma inclusion_refl : inclusion (le_refl A) = Hom.id _ := rfl

@[simp] lemma inclusion_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (inclusion h').comp (inclusion h) = inclusion (h.trans h') := rfl

lemma inclusion_injective (h : A ≤ A') : Injective ((inclusion h).f i) :=
  fun _ _ e => A.val_ext (congrArg A'.val e)

@[simp] lemma projection_π_apply (h : A ≤ A') (x : X.E i) :
    (projection h).f i (A.π.f i x) = A'.π.f i x := rfl

@[simp] lemma projection_π (h : A ≤ A') : (projection h).comp A.π = A'.π := rfl

@[simp] lemma projection_refl : projection (le_refl A) = Hom.id _ := Hom.mapQuot_id

@[simp] lemma projection_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (projection h').comp (projection h) = projection (h.trans h') :=
  A.π_cancel (by simp [Hom.comp_assoc])

lemma projection_surjective (h : A ≤ A') : Surjective ((projection h).f i) := by
  intro x
  obtain ⟨x,rfl⟩ := A'.π_surjective x
  exact ⟨_, projection_π_apply h x⟩

variable [X.Scalar R] [A.Stable R] [A'.Stable R]

@[simp] lemma linear_inclusion (h : A ≤ A') : (inclusion h).Linear R :=
  Hom.linear_id.restrict _

@[simp] lemma linear_projection (h : A ≤ A') : (projection h).Linear R :=
  Hom.linear_id.mapQuot _

end Subcomplex

namespace Pairing

def MapsTo (p : Pairing X Y Z) (A : X.Subcomplex) (B : Y.Subcomplex) (C : Z.Subcomplex) :
    Prop :=
  ∀ ⦃i j k⦄ (h : i+j=k) ⦃x y⦄, x ∈ A i → y ∈ B j → p.f h x y ∈ C k

variable (p : Pairing X Y Z) {A B} {C : Z.Subcomplex}

lemma MapsTo.flip {p : Pairing X Y Z} (m : p.MapsTo A B C) : p.flip.MapsTo B A C :=
  fun _ _ _ _ _ _ hy hx => (C _).zsmul_mem (m _ hx hy) _

def codRestrict (C : Z.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k) x y, p.f h x y ∈ C k) :
    Pairing X Y C.cx where
  f h := biAdd (fun x y => C.sub _ (m h x y))
    (by intros; apply Subcomplex.val_ext; simp) (by intros; apply Subcomplex.val_ext; simp)
  leibniz h hi hj hk x y := C.val_ext (p.leibniz h hi hj hk x y)

@[simp] lemma val_codRestrict (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    C.val ((p.codRestrict C m).f h x y) = p.f h x y := rfl

def restrict (m : p.MapsTo A B C) : Pairing A.cx B.cx C.cx :=
  (p.pre A.ι B.ι).codRestrict C (fun _ _ _ h x y => m h (A.val_mem x) (B.val_mem y))

@[simp] lemma val_restrict (m : p.MapsTo A B C) (h : i+j=k)
    (x : A.cx.E i) (y : B.cx.E j) :
    C.val ((p.restrict m).f h x y) = p.f h (A.val x) (B.val y) := rfl

lemma maps_restrict (m : p.MapsTo A B C) :
    (p.restrict m).Maps p A.ι B.ι C.ι := by intro i j k h x y; rfl

def descLeft (A : X.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k), ∀ x ∈ A i, ∀ y, p.f h x y = 0) :
    Pairing A.quot Y Z where
  f h := QuotAb.lift (p.f h) (fun x hx => AddMonoidHom.ext (m h x hx))
  leibniz h hi hj hk x y := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact p.leibniz h hi hj hk x y

@[simp] lemma descLeft_π (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.descLeft A m).f h (A.π.f i x) y = p.f h x y := rfl

def descRight (B : Y.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k) x, ∀ y ∈ B j, p.f h x y = 0) :
    Pairing X B.quot Z where
  f h := (QuotAb.lift (p.f h).flip (fun y hy => AddMonoidHom.ext fun x => m h x y hy)).flip
  leibniz h hi hj hk x y := by
    obtain ⟨y,rfl⟩ := B.π_surjective y
    exact p.leibniz h hi hj hk x y

@[simp] lemma descRight_π (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.descRight B m).f h x (B.π.f j y) = p.f h x y := rfl

def mapQuot (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    Pairing A.quot B.quot C.quot :=
  ((p.post C.π).descLeft A (fun _ _ _ h _ hx _ => (C.π_eq_zero _).mpr (l h hx trivial))).descRight
    B (by
      intro i j k h x y hy
      obtain ⟨x,rfl⟩ := A.π_surjective x
      exact (C.π_eq_zero _).mpr (r h trivial hy))

@[simp] lemma mapQuot_π (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C)
    (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.mapQuot l r).f h (A.π.f i x) (B.π.f j y) = C.π.f k (p.f h x y) := rfl

lemma maps_mapQuot (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    p.Maps (p.mapQuot l r) A.π B.π C.π := by intro i j k h x y; rfl

variable {p} [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma Bilinear.codRestrict [C.Stable R] (hp : p.Bilinear R) (m) :
    (p.codRestrict C m).Bilinear R := by
  constructor
  · intro i j k e r x y; exact C.val_ext (hp.left e r x y)
  · intro i j k e r x y; exact C.val_ext (hp.right e r x y)

lemma Bilinear.descLeft [A.Stable R] (hp : p.Bilinear R) (m) :
    (p.descLeft A m).Bilinear R := by
  constructor <;> intro i j k e r x y <;> obtain ⟨x,rfl⟩ := A.π_surjective x
  · exact hp.left e r x y
  · exact hp.right e r x y

lemma Bilinear.descRight [B.Stable R] (hp : p.Bilinear R) (m) :
    (p.descRight B m).Bilinear R := by
  constructor <;> intro i j k e r x y <;> obtain ⟨y,rfl⟩ := B.π_surjective y
  · exact hp.left e r x y
  · exact hp.right e r x y

variable [A.Stable R] [B.Stable R] [C.Stable R]

lemma Bilinear.restrict (hp : p.Bilinear R) (m : p.MapsTo A B C) :
    (p.restrict m).Bilinear R :=
  (hp.pre A.linear_ι B.linear_ι).codRestrict _

lemma Bilinear.mapQuot (hp : p.Bilinear R) (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    (p.mapQuot l r).Bilinear R :=
  ((hp.post C.linear_π).descLeft _).descRight _

end Pairing
end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
section

/-!
# Truncations

`X.truncLE n` the good upper truncation (as a subcomplex). Its
projection `truncLE.proj` to Hⁿ in degree n and adjacent
fiber sequences.
`X.truncGEKer n` the subcomplex whose quotient `X.truncGE n` is
the good lower truncation.
`X.cut n` the subcomplex in degrees ≥ n, and projection
`cut.proj` to term n.
All functorial and compatible with scalars. `Pairing` restricts
to the upper truncation (multiplicatively); likewise to the cuts.
-/

section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx} {Z : Cx}
  {i j k n : ℤ} {R : Type*} [Ring R]

def IsHLE (X : Cx) (n : ℤ) := ∀ i, n < i → Subsingleton (X.H i)
def IsHGE (X : Cx) (n : ℤ) := ∀ i, i < n → Subsingleton (X.H i)

def BoundedAbove (X : Cx) := ∃ n, X.IsLE n

def HBoundedAbove (X : Cx) := ∃ n, X.IsHLE n
def HBoundedBelow (X : Cx) := ∃ n, X.IsHGE n

lemma IsLE.H (h : X.IsLE n) : X.IsHLE n := fun i hi => by have := h i hi; infer_instance
lemma IsGE.H (h : X.IsGE n) : X.IsHGE n := fun i hi => by have := h i hi; infer_instance

lemma BoundedAbove.hBoundedAbove (h : X.BoundedAbove) : X.HBoundedAbove := by
  obtain ⟨n,h⟩ := h; exact ⟨n,h.H⟩

lemma BoundedBelow.hBoundedBelow (h : X.BoundedBelow) : X.HBoundedBelow := by
  obtain ⟨n,h⟩ := h; exact ⟨n,h.H⟩

lemma IsLE.cycle (h : X.IsLE n) (x : X.E n) : X.Cycle x := (h _ (by omega)).elim ..

lemma IsGE.bdry_iff (h : X.IsGE n) (x : X.E n) : X.Bdry x ↔ x = 0 := by
  have := h (n-1) (by omega)
  exact ⟨by rintro ⟨y,rfl⟩; rw [this.elim y 0,map_zero], by rintro rfl; exact bdry_zero⟩

lemma bijective_of_subsingletons {A B : Type*} [Nonempty A] (f : A → B)
    (a : Subsingleton A) (b : Subsingleton B) : Bijective f :=
  ⟨fun _ _ _ => a.elim .., fun _ => ⟨Classical.ofNonempty, b.elim ..⟩⟩

lemma bijective_H_iff_square {X' : Cx} {Y' : Cx} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} {f' : (OAI.NumberTheory.Transcendence.Cx.Hom (X') (Y'))}
    {a : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (X'))} {b : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Y'))}
    (w : f'.comp a = b.comp f) (ha : Bijective (a.H i)) (hb : Bijective (b.H i)) :
    Bijective (f.H i) ↔ Bijective (f'.H i) := by
  have e : f'.H i ∘ (a.H i) = b.H i ∘ (f.H i) := by
    change ⇑((f'.H i).comp _) = ⇑((b.H i).comp _)
    rw [← Hom.comp_H, ← Hom.comp_H, w]
  rw [← Bijective.of_comp_iff' hb, ← e, Bijective.of_comp_iff _ ha]

/-! ## Good upper truncation -/

/-- The good truncation ≤ n. -/
def truncLE (X : Cx) (n : ℤ) : X.Subcomplex where
  obj i := {
    carrier := { x | (i = n → X.Cycle x) ∧ (n < i → x = 0) }
    zero_mem' := ⟨fun _ => cycle_zero, fun _ => rfl⟩
    , add_mem' hx hy := ⟨fun h => (hx.1 h).add (hy.1 h), fun h => by rw [hx.2 h,hy.2 h,add_zero]⟩
    neg_mem' hx := ⟨fun h => (hx.1 h).neg, fun h => by rw [hx.2 h,neg_zero]⟩ }
  d_mem {i j} h _ hx := by
    refine ⟨fun _ => cycle_d .., fun _ => ?_⟩
    by_cases hi : i = n
    · exact (hx.1 hi).d_zero h
    · rw [hx.2 (by omega), map_zero]

namespace truncLE

lemma mem (x : X.E i) :
    x ∈ X.truncLE n i ↔ (i = n → X.Cycle x) ∧ (n < i → x = 0) := Iff.rfl

instance [X.Scalar R] : (X.truncLE n).Stable R :=
  ⟨fun r _ hx => ⟨fun h => (hx.1 h).smul r, fun h => by rw [hx.2 h, smul_zero]⟩⟩

lemma obj_of_lt (hi : i < n) : X.truncLE n i = ⊤ := by
  ext; simp [mem, hi.ne, hi.not_gt]

lemma obj_eq : X.truncLE n n = X.cycles n := by ext; simp [mem]

@[simp] lemma mem_eq (x : X.E n) : x ∈ X.truncLE n n ↔ X.Cycle x := by simp [mem]

lemma cycle_val (x : (X.truncLE n).cx.E n) : X.Cycle ((X.truncLE n).val x) :=
  (mem_eq _).mp ((X.truncLE n).val_mem x)

lemma obj_of_gt (hi : n < i) : X.truncLE n i = ⊥ := by
  ext; simp [mem, hi.ne', hi]

lemma isLE : (X.truncLE n).cx.IsLE n :=
  fun _ h => (Subcomplex.cx_zero_iff _).mpr (obj_of_gt h)

lemma isGE (h : X.IsGE i) : (X.truncLE n).cx.IsGE i :=
  fun _ hi => by have := h _ hi; infer_instance

lemma eq_top (h : X.IsLE n) : X.truncLE n = ⊤ :=
  top_unique (fun _ x _ => ⟨by rintro rfl; exact h.cycle x, fun hi => (h _ hi).elim ..⟩)

lemma H_injective (i : ℤ) : Injective ((X.truncLE n).ι.H i) := by
  obtain hi|hi := le_or_gt i n
  · rw [Hom.H_inj_iff]
    rintro x hx ⟨y,hy⟩
    exact ⟨(X.truncLE n).sub y (by rw [obj_of_lt (by omega)]; trivial),
      (X.truncLE n).val_ext hy⟩
  · exact fun _ => by intros; exact (isLE.H _ hi).elim ..

@[simp] lemma cycle (x : (X.truncLE n).cx.E n) : (X.truncLE n).cx.Cycle x := isLE.cycle x

lemma H_bijective (hi : i ≤ n) : Bijective ((X.truncLE n).ι.H i) := by
  refine ⟨H_injective i, (Hom.H_surj_iff _ i).mpr ?_⟩
  intro x hx
  have hmem : x ∈ (X.truncLE n).obj i :=
    (mem x).mpr ⟨fun _ => hx, fun h => (hi.not_gt h).elim⟩
  refine ⟨(X.truncLE n).sub x hmem, ?_, ?_⟩
  · exact ((X.truncLE n).cycle_sub x hmem).mpr hx
  · change X.Bdry (x - x)
    rw [sub_self]
    exact bdry_zero

lemma qiso_iff : (X.truncLE n).ι.Qiso ↔ X.IsHLE n := by
  constructor
  · intro q i hi
    exact ((q.equiv i).toEquiv.subsingleton_congr).mp (isLE.H _ hi)
  · intro h i
    obtain hi|hi := le_or_gt i n
    · exact H_bijective hi
    · exact bijective_of_subsingletons _ (isLE.H _ hi) (h _ hi)

lemma of_isLE (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : X.IsLE n) (x : X.E i) :
    f.f i x ∈ Y.truncLE n i :=
  ⟨by rintro rfl; exact (h.cycle x).map f, fun hi => by rw [(h i hi).elim x 0, map_zero]⟩

def lift (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : X.IsLE n) : (OAI.NumberTheory.Transcendence.Cx.Hom (X) ((Y.truncLE n).cx)) :=
  (Y.truncLE n).lift f (fun _ => of_isLE f h)

@[simp] lemma val_lift (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : X.IsLE n) (x : X.E i) :
    (Y.truncLE n).val ((lift f h).f i x) = f.f i x := rfl

@[simp] lemma ι_lift (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : X.IsLE n) :
    (Y.truncLE n).ι.comp (lift f h) = f := rfl

lemma le {A : X.Subcomplex} (h : A.cx.IsLE n) : A ≤ X.truncLE n :=
  fun _ x hx => of_isLE A.ι h (A.sub x hx)

lemma mono (h : i ≤ j) : X.truncLE i ≤ X.truncLE j :=
  le (fun _ ha => isLE _ (h.trans_lt ha))

lemma mapsTo (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) : f.MapsTo (X.truncLE n) (Y.truncLE n) :=
  fun _ _ hx => ⟨fun h => (hx.1 h).map f, fun h => by rw [hx.2 h,map_zero]⟩

lemma restrict_qiso (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) :
    (f.restrict (mapsTo f n)).Qiso ↔ ∀ i, i ≤ n → Bijective (f.H i) := by
  have e i (hi : i ≤ n) :=
    bijective_H_iff_square (f.ι_restrict (mapsTo f n)).symm (H_bijective hi) (H_bijective hi)
  refine ⟨fun h i hi => (e i hi).mp (h i), fun h i => ?_⟩
  obtain hi|hi := le_or_gt i n
  · exact (e i hi).mpr (h i hi)
  · exact bijective_of_subsingletons _ (isLE.H _ hi) (isLE.H _ hi)

lemma pairing (p : Pairing X Y Z) (h : i+j ≤ k) :
    p.MapsTo (X.truncLE i) (Y.truncLE j) (Z.truncLE k) := by
  intro u v w e x y hx hy
  by_cases hu : i < u
  · rw [hx.2 hu]; simp
  by_cases hv : j < v
  · rw [hy.2 hv]; simp
  exact ⟨fun _ => p.cycle e (hx.1 (by omega)) (hy.1 (by omega)), by intro; omega⟩

/-- Projection to cohomology. -/
def proj (X : Cx) (n : ℤ) : (OAI.NumberTheory.Transcendence.Cx.Hom ((X.truncLE n).cx) (single n (X.H n))) :=
  single.lift {
    toFun := fun x => X.cl ((X.truncLE n).val x)
    map_zero' := by simp
    map_add' := by simp }
    (by rintro _ ⟨y,rfl⟩; simp)

@[simp] lemma val_proj (x : (X.truncLE n).cx.E n) :
    single.val ((proj X n).f n x) = X.cl ((X.truncLE n).val x) := by simp [proj]

lemma naturality (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) :
    (single.map n (f.H n)).comp (proj X n) =
      (proj Y n).comp (f.restrict (mapsTo f n)) := by
  apply single.lift_ext; simp

lemma H_proj (x : (X.truncLE n).cx.H n) :
    single.HEquiv n _ ((proj X n).H n x) = (X.truncLE n).ι.H n x := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x; simp

@[simp] lemma linear_proj [X.Scalar R] : (proj X n).Linear R := by
  intro i r x
  by_cases h : i = n
  · subst i; apply Cx.single.ext; simp
  · exact (single.subsingleton h).elim ..

lemma pairing_proj (p : Pairing X Y Z) (h : i+j=k) :
    (p.restrict (pairing p h.le)).Maps (single.pairing h (p.H h))
      (proj X i) (proj Y j) (proj Z k) := by
  intro u v w e x y
  by_cases hw : w = k
  · obtain rfl := hw
    by_cases hu : i < u
    · rw [(isLE _ hu).elim x 0]; simp
    by_cases hv : j < v
    · rw [(isLE _ hv).elim y 0]; simp
    obtain rfl : u = i := by omega
    obtain rfl : v = j := by omega
    apply Cx.single.ext; simp
  · exact (single.subsingleton hw).elim ..

lemma proj_surjective (i : ℤ) : Surjective ((proj X n).f i) := by
  intro a
  by_cases hi : i = n
  · subst i
    obtain ⟨x,hx,h⟩ := cl_surj (single.val a)
    exact ⟨(X.truncLE n).sub x ((mem_eq x).mpr hx), single.ext (by simp [h])⟩
  · exact ⟨0, (single.subsingleton hi).elim ..⟩

end truncLE

/-! ## Good lower truncation -/

/-- Subcomplex cutting out the good truncation ≥ n. -/
def truncGEKer (X : Cx) (n : ℤ) : X.Subcomplex where
  obj i := {
    carrier := { x | (i = n → X.Bdry x) ∧ (n < i → x = 0) }
    zero_mem' := ⟨fun _ => bdry_zero, fun _ => rfl⟩
    , add_mem' hx hy := ⟨fun h => (hx.1 h).add (hy.1 h), fun h => by rw [hx.2 h,hy.2 h,add_zero]⟩
    neg_mem' hx := ⟨fun h => (hx.1 h).neg, fun h => by rw [hx.2 h,neg_zero]⟩ }
  d_mem {i j} h _ hx := by
    refine ⟨fun _ => bdry_d .., fun _ => ?_⟩
    by_cases hi : i = n
    · exact (hx.1 hi).cycle.d_zero h
    · rw [hx.2 (by omega), map_zero]

abbrev truncGE (X : Cx) (n : ℤ) := (X.truncGEKer n).quot

namespace truncGEKer

lemma mem (x : X.E i) :
    x ∈ X.truncGEKer n i ↔ (i = n → X.Bdry x) ∧ (n < i → x = 0) := Iff.rfl

instance [X.Scalar R] : (X.truncGEKer n).Stable R :=
  ⟨fun r _ hx => ⟨fun h => (hx.1 h).smul r, fun h => by rw [hx.2 h, smul_zero]⟩⟩

lemma obj_of_lt (hi : i < n) : X.truncGEKer n i = ⊤ := by
  ext; simp [mem, hi.ne, hi.not_gt]

lemma obj_eq : X.truncGEKer n n = X.boundaries n := by ext; simp [mem]

@[simp] lemma mem_eq (x : X.E n) : x ∈ X.truncGEKer n n ↔ X.Bdry x := by simp [mem]

lemma obj_of_gt (hi : n < i) : X.truncGEKer n i = ⊥ := by
  ext; simp [mem, hi.ne', hi]

lemma le : X.truncGEKer n ≤ X.truncLE n :=
  fun _ _ hx => ⟨fun h => (hx.1 h).cycle, hx.2⟩

lemma of_lt (h : i < n) : X.truncLE i ≤ X.truncGEKer n :=
  fun _ _ hx => ⟨fun e => by rw [hx.2 (by omega)]; simp, fun _ => hx.2 (by omega)⟩

lemma mono (h : i ≤ j) : X.truncGEKer i ≤ X.truncGEKer j := by
  obtain h|rfl := h.lt_or_eq
  · exact le.trans (of_lt h)
  · exact le_rfl

lemma mapsTo (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) : f.MapsTo (X.truncGEKer n) (Y.truncGEKer n) :=
  fun _ _ hx => ⟨fun h => (hx.1 h).map f, fun h => by rw [hx.2 h,map_zero]⟩

lemma of_isGE (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : Y.IsGE n) {x : X.E i} (hx : x ∈ X.truncGEKer n i) :
    f.f i x = 0 := by
  obtain hi|rfl|hi := lt_trichotomy i n
  · exact (h i hi).elim ..
  · exact (h.bdry_iff _).mp ((hx.1 rfl).map f)
  · rw [hx.2 hi,map_zero]

lemma eq_bot (h : X.IsGE n) : X.truncGEKer n = ⊥ :=
  le_bot_iff.mp (fun _ _ hx => of_isGE (Hom.id _) h hx)

lemma H_injective (i : ℤ) : Injective ((X.truncGEKer n).ι.H i) := by
  obtain hi|hi := le_or_gt i n
  · rw [Hom.H_inj_iff]
    rintro x hx ⟨y,hy⟩
    exact ⟨(X.truncGEKer n).sub y (by rw [obj_of_lt (by omega)]; trivial),
      (X.truncGEKer n).val_ext hy⟩
  · have : Subsingleton ((X.truncGEKer n).cx.E i) :=
      (Subcomplex.cx_zero_iff _).mpr (obj_of_gt hi)
    exact fun _ => by intros; exact Subsingleton.elim ..

lemma H_zero (hi : n ≤ i) : Subsingleton ((X.truncGEKer n).cx.H i) := by
  rw [exact_iff]
  intro x hx
  have hh : X.Bdry ((X.truncGEKer n).val x) := by
    have hm := (X.truncGEKer n).val_mem x
    rcases hi.lt_or_eq with hi|rfl
    · rw [hm.2 hi]; exact bdry_zero
    · exact hm.1 rfl
  exact (Hom.H_inj_iff (X.truncGEKer n).ι i).mp (H_injective i) x hx hh

lemma qiso_inclusion (h : i+1=n) :
    (Subcomplex.inclusion (of_lt (X := X) (by omega : i < n))).Qiso := by
  intro j
  have e :
      ((X.truncGEKer n).ι.H j) ∘
        ((Subcomplex.inclusion (of_lt (X := X) (by omega : i < n))).H j) =
      (X.truncLE i).ι.H j := by
    rw [← AddMonoidHom.coe_comp, ← Hom.comp_H, Subcomplex.ι_inclusion]
  obtain hj|hj := le_or_gt j i
  · have m := truncLE.H_bijective (X := X) hj
    rw [← e] at m
    refine ⟨m.1.of_comp, fun x => ?_⟩
    obtain ⟨y,hy⟩ := m.2 ((X.truncGEKer n).ι.H j x)
    exact ⟨y,H_injective j hy⟩
  · exact bijective_of_subsingletons _ (truncLE.isLE.H _ hj) (H_zero (by omega))

end truncGEKer

namespace truncGE
open truncGEKer

def desc (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : Y.IsGE n) : (OAI.NumberTheory.Transcendence.Cx.Hom (X.truncGE n) (Y)) :=
  (X.truncGEKer n).desc f (fun _ _ => of_isGE f h)

@[simp] lemma desc_π_apply (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : Y.IsGE n) (x : X.E i) :
    (desc f h).f i ((X.truncGEKer n).π.f i x) = f.f i x := rfl

@[simp] lemma desc_π (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : Y.IsGE n) :
    (desc f h).comp (X.truncGEKer n).π = f := rfl

lemma isGE : (X.truncGE n).IsGE n :=
  fun _ h => (Subcomplex.quot_zero_iff _).mpr (obj_of_lt h)

lemma isLE (h : X.IsLE i) : (X.truncGE n).IsLE i :=
  fun _ hi => by have := h _ hi; infer_instance

lemma H_surjective (i : ℤ) : Surjective ((X.truncGEKer n).π.H i) := by
  obtain hi|hi := lt_or_ge i n
  · exact fun _ => ⟨0, (isGE.H i hi).elim ..⟩
  · exact surj_of_exact_zero ((X.truncGEKer n).shortExact.les.right rfl)
      (H_zero (by omega))

lemma H_bijective (hi : n ≤ i) : Bijective ((X.truncGEKer n).π.H i) :=
  ⟨inj_of_exact_zero ((X.truncGEKer n).shortExact.les.mid i) (H_zero hi), H_surjective i⟩

lemma qiso_iff : (X.truncGEKer n).π.Qiso ↔ X.IsHGE n := by
  constructor
  · intro q i hi
    exact ((q.equiv i).toEquiv.subsingleton_congr).mpr (isGE.H _ hi)
  · intro h i
    obtain hi|hi := lt_or_ge i n
    · exact bijective_of_subsingletons _ (h _ hi) (isGE.H _ hi)
    · exact H_bijective hi

lemma mapQuot_qiso (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) :
    (f.mapQuot (mapsTo f n)).Qiso ↔ ∀ i, n ≤ i → Bijective (f.H i) := by
  have e i (hi : n ≤ i) :=
    bijective_H_iff_square (f.mapQuot_π (mapsTo f n)) (H_bijective hi) (H_bijective hi)
  refine ⟨fun h i hi => (e i hi).mpr (h i), fun h i => ?_⟩
  obtain hi|hi := le_or_gt n i
  · exact (e i hi).mp (h i hi)
  · exact bijective_of_subsingletons _ (isGE.H _ hi) (isGE.H _ hi)

/-- Inclusion of the lowest cohomology group. -/
def incl (X : Cx) (n : ℤ) : (OAI.NumberTheory.Transcendence.Cx.Hom (single n (X.H n)) (X.truncGE n)) :=
  single.desc (X.desc ((X.truncGEKer n).π.f n)
    (by simp) (by simp))
    (by
      intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      simp [hx])

lemma incl_cl {x : X.E n} (hx : X.Cycle x) :
    (incl X n).f n (single.mk n (X.cl x)) = (X.truncGEKer n).π.f n x := by
  simp [incl,hx]

lemma naturality (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) :
    (f.mapQuot (mapsTo f n)).comp (incl X n) =
      (incl Y n).comp (single.map n (f.H n)) := by
  apply single.desc_ext
  intro a
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  simp [incl_cl,hx]

lemma H_incl (x : (single n (X.H n)).H n) :
    (incl X n).H n x = (X.truncGEKer n).π.H n (single.HEquiv n _ x) := by
  obtain ⟨x,rfl⟩ := (single.HEquiv n _).symm.surjective x
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  simp [single.HEquiv_symm_apply,hx,incl_cl]

@[simp] lemma linear_incl [X.Scalar R] : (incl X n).Linear R := by
  intro i r x
  by_cases hi : i = n
  · subst i
    obtain ⟨a,ha,he⟩ := cl_surj (single.val x)
    have eq : single.mk n (X.cl a) = x := single.ext he
    rw [← eq, show r • single.mk n (X.cl a) = single.mk n (X.cl (r • a)) by apply Cx.single.ext; simp [ha]]
    rw [incl_cl (ha.smul r), incl_cl ha, Subcomplex.π_smul]
  · rw [(single.subsingleton hi).elim x 0]; simp

lemma diamond (n : ℤ) :
    (incl X n).comp (truncLE.proj X n) =
      (X.truncGEKer n).π.comp (X.truncLE n).ι := by
  apply Cx.Hom.ext; intro i x
  obtain hi|hi|hi := lt_trichotomy i n
  · exact (isGE i hi).elim ..
  · subst i
    simp only [Hom.comp_f, AddMonoidHom.comp_apply, Subcomplex.ι_f]
    rw [← single.mk_val ((truncLE.proj X n).f n x), truncLE.val_proj,
      incl_cl (truncLE.cycle_val x)]
  · rw [(truncLE.isLE _ hi).elim x 0,map_zero,map_zero]

end truncGE

/-! ## Truncation fiber sequences -/

/-- A simple truncation test. -/
lemma FiberSeq.of_split_range {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))} (H : Homotopy (g.comp f) 0)
    (n : ℤ) (hx : X.IsHLE n) (hz : Z.IsHGE (n+1))
    (hf : ∀ i, i ≤ n → Bijective (f.H i))
    (hg : ∀ i, n < i → Bijective (g.H i)) :
    FiberSeq f g H := by
  constructor
  intro i
  obtain hi|hi := le_or_gt i n
  · have hp : Bijective ((fiber.π g).H i) :=
      ⟨inj_of_exact_zero ((fiber.les g).left (sub_add_cancel i 1)) (hz _ (by omega)),
       surj_of_exact_zero ((fiber.les g).mid i) (hz _ (by omega))⟩
    rw [← Bijective.of_comp_iff' hp, ← AddMonoidHom.coe_comp, ← Hom.comp_H, fiber.π_lift]
    exact hf i hi
  · have e : Subsingleton ((fiber g).H i) := by
      have h := sub_add_cancel i 1
      refine zero_of_exact_surj_inj ((fiber.les g).right h) ((fiber.les g).left h)
        ((fiber.les g).mid i) ?_ (hg i hi).1
      obtain hj|hj := lt_or_ge n (i-1)
      · exact (hg _ hj).2
      · exact fun _ => ⟨0,(hz _ (by omega)).elim ..⟩
    exact bijective_of_subsingletons _ (hx _ hi) e

lemma zero_of_isLE_isGE (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (hx : X.IsLE i) (hy : Y.IsGE j) (h : i < j) :
    f = 0 := by
  apply Cx.Hom.ext; intro k x
  obtain hk|hk := lt_or_ge i k
  · rw [(hx _ hk).elim x 0,map_zero,map_zero]
  · exact (hy _ (by omega)).elim ..

lemma truncFiberSeq (X : Cx) (h : i+1=j) :
    FiberSeq (X.truncLE i).ι (X.truncGEKer j).π
      (Homotopy.ofEq (zero_of_isLE_isGE _ truncLE.isLE truncGE.isGE (by omega))) := by
  subst j
  exact FiberSeq.of_split_range _ i truncLE.isLE.H truncGE.isGE.H
    (fun _ => truncLE.H_bijective) (fun _ _ => truncGE.H_bijective (by omega))

namespace truncLE

lemma inclusion_H_bijective (h : i ≤ j) (hk : k ≤ i) :
    Bijective ((Subcomplex.inclusion (mono (X := X) h)).H k) := by
  rw [← Bijective.of_comp_iff' (H_bijective (X := X) (hk.trans h)),
    ← AddMonoidHom.coe_comp, ← Hom.comp_H, Subcomplex.ι_inclusion]
  exact H_bijective hk

lemma proj_H_bijective : Bijective ((proj X n).H n) := by
  rw [← Bijective.of_comp_iff' (single.HEquiv n (X.H n)).bijective,
    show single.HEquiv n (X.H n) ∘ (proj X n).H n = (X.truncLE n).ι.H n from funext H_proj]
  exact H_bijective le_rfl

lemma fiberSeq (X : Cx) (h : i+1=j) :
    FiberSeq (Subcomplex.inclusion (mono (X := X) (by omega : i ≤ j))) (proj X j)
      (Homotopy.ofEq (zero_of_isLE_isGE _ isLE single.isGE (by omega))) := by
  subst j
  refine FiberSeq.of_split_range _ i isLE.H single.isGE.H
    (fun _ hk => inclusion_H_bijective (by omega) hk) ?_
  intro k hk
  obtain hk|hk := (show i+1 ≤ k by omega).lt_or_eq
  · exact bijective_of_subsingletons _ (isLE.H _ hk) (single.isLE.H _ hk)
  · subst k; exact proj_H_bijective

lemma proj_zero_iff (x : (X.truncLE n).cx.E i) :
    (proj X n).f i x = 0 ↔ (X.truncLE n).val x ∈ X.truncGEKer n i := by
  obtain hi|hi|hi := lt_trichotomy i n
  · rw [truncGEKer.obj_of_lt hi]
    exact iff_of_true ((single.subsingleton hi.ne).elim ..) trivial
  · subst i
    have ex {a b : (Cx.single n (X.H n)).E n} : a = b ↔ Cx.single.val a = Cx.single.val b :=
      ⟨fun h => congrArg _ h, Cx.single.ext⟩
    rw [ex, map_zero, val_proj, cl_eq_zero (cycle_val _), truncGEKer.mem_eq]
  · rw [(isLE i hi).elim x 0]
    simp

lemma shortExact (X : Cx) (n : ℤ) :
    ShortExact (Subcomplex.inclusion truncGEKer.le) (proj X n) where
  inj _ := Subcomplex.inclusion_injective _
  surj _ := proj_surjective _
  exact i x := by
    rw [proj_zero_iff, Subcomplex.mem_iff, Set.mem_range]
    exact exists_congr fun _ => by rw [Subcomplex.val_ext_iff,Subcomplex.val_inclusion]

end truncLE

namespace truncGE

lemma projection_H_bijective (h : i ≤ j) (hk : j ≤ k) :
    Bijective ((Subcomplex.projection (truncGEKer.mono (X := X) h)).H k) := by
  rw [← Bijective.of_comp_iff _ (H_bijective (X := X) (h.trans hk)),
    ← AddMonoidHom.coe_comp, ← Hom.comp_H, Subcomplex.projection_π]
  exact H_bijective hk

lemma incl_H_bijective : Bijective ((incl X n).H n) := by
  rw [show ((incl X n).H n : _ → _) =
    (X.truncGEKer n).π.H n ∘ single.HEquiv n (X.H n) from funext H_incl]
  exact (H_bijective le_rfl).comp (single.HEquiv n _).bijective

lemma fiberSeq (X : Cx) (h : i+1=j) :
    FiberSeq (incl X i) (Subcomplex.projection (truncGEKer.mono (by omega : i ≤ j)))
      (Homotopy.ofEq (zero_of_isLE_isGE _ single.isLE isGE (by omega))) := by
  subst j
  refine FiberSeq.of_split_range _ i single.isLE.H isGE.H ?_
    (fun _ hk => projection_H_bijective (by omega) (by omega))
  intro k hk
  obtain hk|hk := hk.lt_or_eq
  · exact bijective_of_subsingletons _ (single.isGE.H _ hk) (isGE.H _ hk)
  · subst k; exact incl_H_bijective

end truncGE

/-! ## Stupid truncations -/

/-- Subcomplex of terms in degrees ≥ n. -/
def cut (X : Cx) (n : ℤ) : X.Subcomplex where
  obj i := supported (n ≤ i) (X.E i)
  d_mem _ _ hx := fun _ => by rw [hx (by omega),map_zero]

namespace cut

lemma mem (x : X.E i) : x ∈ X.cut n i ↔ (¬ n ≤ i → x = 0) := Iff.rfl

instance [X.Scalar R] : (X.cut n).Stable R :=
  ⟨fun _ _ hx h => by rw [hx h,smul_zero]⟩

lemma obj_of_lt (hi : i < n) : X.cut n i = ⊥ := by ext; simp [mem, hi.not_ge]
lemma obj_of_ge (hi : n ≤ i) : X.cut n i = ⊤ := by ext; simp [mem,hi]

lemma isGE : (X.cut n).cx.IsGE n :=
  fun _ hi => (Subcomplex.cx_zero_iff _).mpr (obj_of_lt hi)
lemma quot_isLE : (X.cut n).quot.IsLE (n-1) :=
  fun _ _ => (Subcomplex.quot_zero_iff _).mpr (obj_of_ge (by omega))

lemma eq_bot (h : X.IsLE i) (e : i < n) : X.cut n = ⊥ := by
  rw [← le_bot_iff]
  intro j x hx
  rw [Subcomplex.bot_obj, AddSubgroup.mem_bot]
  obtain hj|hj := le_or_gt n j
  · exact (h _ (e.trans_le hj)).elim ..
  · exact hx hj.not_ge

lemma eq_top (h : X.IsGE n) : X.cut n = ⊤ :=
  top_unique (fun i _ _ hi => (h i (not_le.mp hi)).elim ..)

lemma antitone (h : i ≤ j) : X.cut j ≤ X.cut i :=
  fun _ _ hx hi => hx (by omega)

lemma mapsTo (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) : f.MapsTo (X.cut n) (Y.cut n) :=
  fun _ _ hx hi => by rw [hx hi,map_zero]

lemma pairing (p : Pairing X Y Z) (h : k ≤ i+j) :
    p.MapsTo (X.cut i) (Y.cut j) (Z.cut k) := by
  intro a b c e x y hx hy h'
  obtain ha|ha := lt_or_ge a i
  · rw [hx ha.not_ge]; simp
  · rw [hy (by omega), map_zero]

lemma val_bijective (hi : n ≤ i) : Bijective ((X.cut n).val (i := i)) :=
  ⟨(X.cut n).val_injective, fun x => ((X.cut n).mem_iff x).mp (by rw [obj_of_ge hi]; trivial)⟩

lemma H_surjective (hi : n ≤ i) : Surjective ((X.cut n).ι.H i) := by
  rw [Hom.H_surj_iff]
  intro x hx
  exact ⟨(X.cut n).sub x (by rw [obj_of_ge hi]; trivial), by simp [hx], by simp⟩

lemma H_bijective (hi : n < i) : Bijective ((X.cut n).ι.H i) := by
  refine ⟨?_, H_surjective hi.le⟩
  exact inj_of_exact_zero ((X.cut n).shortExact.les.left (sub_add_cancel i 1))
    (quot_isLE.H _ (by omega))

lemma π_bijective (hi : i < n) : Bijective ((X.cut n).π.f i) :=
  ⟨inj_of_exact_zero ((X.cut n).shortExact.exact _) (isGE _ hi), (X.cut n).π_surjective⟩

lemma π_H_injective (hi : i < n) : Injective ((X.cut n).π.H i) :=
  inj_of_exact_zero ((X.cut n).shortExact.les.mid _) (isGE.H _ hi)

lemma π_H_bijective (hi : i+1 < n) : Bijective ((X.cut n).π.H i) :=
  ⟨π_H_injective (by omega),
   surj_of_exact_zero ((X.cut n).shortExact.les.right rfl) (isGE.H _ hi)⟩

def proj (X : Cx) (n : ℤ) : (OAI.NumberTheory.Transcendence.Cx.Hom ((X.cut n).cx) (single n (X.E n))) :=
  single.lift (X.cut n).val (by intro x hx; rw [(isGE.bdry_iff x).mp hx,map_zero])

@[simp] lemma val_proj (x : (X.cut n).cx.E n) :
    single.val ((proj X n).f n x) = (X.cut n).val x := by simp [proj]

lemma proj_bijective : Bijective ((proj X n).f n) := by
  have e : Bijective (single.val : (single n (X.E n)).E n →+ _) :=
    ⟨fun _ _ => single.ext, fun x => ⟨single.mk n x, rfl⟩⟩
  rw [← Bijective.of_comp_iff' e,
    show single.val ∘ (proj X n).f n = (X.cut n).val from funext val_proj]
  exact val_bijective le_rfl

@[simp] lemma linear_proj [X.Scalar R] : (proj X n).Linear R := by
  intro i r x
  by_cases hi : i = n
  · subst i; apply Cx.single.ext; simp
  · exact (single.subsingleton hi).elim ..

lemma naturality (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (n : ℤ) :
    (single.map n (f.f n)).comp (proj X n) =
      (proj Y n).comp (f.restrict (mapsTo f n)) := by apply single.lift_ext; simp

lemma shortExact (X : Cx) (h : i+1=j) :
    ShortExact (Subcomplex.inclusion (antitone (by omega : i ≤ j))) (proj X i) where
  inj _ := Subcomplex.inclusion_injective _
  exact k x := by
    constructor
    · intro hx
      by_cases hk : j ≤ k
      · exact ⟨(X.cut j).sub ((X.cut i).val x) (by rw [obj_of_ge hk]; trivial), rfl⟩
      · have : x = 0 := by
          by_cases he : k = i
          · subst k; exact proj_bijective.1 (by rw [hx,map_zero])
          · exact (isGE k (by omega)).elim ..
        exact ⟨0,this.symm⟩
    · rintro ⟨x,rfl⟩
      by_cases he : k = i
      · rw [(isGE k (by omega : k < j)).elim x 0, map_zero,map_zero]
      · exact (single.subsingleton he).elim ..
  surj k := by
    by_cases he : k = i
    · subst k; exact proj_bijective.2
    · exact fun _ => ⟨0, (single.subsingleton he).elim ..⟩

lemma pairing_proj (p : Pairing X Y Z) (h : i+j=k) :
    (p.restrict (pairing p h.ge)).Maps (single.pairing h (p.f h))
      (proj X i) (proj Y j) (proj Z k) := by
  intro u v w e x y
  by_cases hw : w = k
  · obtain rfl := hw
    by_cases hu : u < i
    · rw [(isGE _ hu).elim x 0]; simp
    by_cases hv : v < j
    · rw [(isGE _ hv).elim y 0]; simp
    obtain rfl : u = i := by omega
    obtain rfl : v = j := by omega
    apply Cx.single.ext; simp
  · exact (single.subsingleton hw).elim ..

end cut
end OAI.NumberTheory.Transcendence.Cx

end
end
end
